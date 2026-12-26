import GameServer.CheckProof.RenderCache
import GameServer.CheckProof.DotCompletion

open Lean Server Elab

namespace GameServer

private def maxTraceFrames := 512

private inductive TraceEntry where
  | checked (goal : CheckGoal)
  | recorded (index : Nat)

/-- The most recent rendering of each goal, scoped to a single check. -/
structure TraceCache where
  private entries : Std.HashMap MVarId (ContextInfo × TraceEntry) := {}

-- Steps are collected before we know whether the trace fits. Budget one cache
-- slot per allowed frame; additional goals still render and intern normally.
private def TraceCache.insert (cache : TraceCache) (ci : ContextInfo) (id : MVarId)
    (entry : TraceEntry) : TraceCache :=
  if cache.entries.size >= maxTraceFrames && !cache.entries.contains id then cache
  else ⟨cache.entries.insert id (ci, entry)⟩

/-- Seed replay with plain steps only. Hints belong to steps, not frames. -/
def TraceCache.addStep (cache : TraceCache) (ci : ContextInfo) (id : MVarId) (goal : CheckGoal) :
    TraceCache :=
  cache.insert ci id (.checked { goal with hints := #[] })

private def TraceCache.find? (cache : TraceCache) (ci : ContextInfo) (id : MVarId) :
    Option TraceEntry := do
  let (prev, entry) ← cache.entries[id]?
  -- The goal itself can depend on assignments even if all its hypotheses are fixed.
  guard (unsafe ptrEq prev.mctx ci.mctx)
  guard (samePrinterContext prev.toCommandContextInfo ci.toCommandContextInfo)
  return entry

-- Plain frames have no hints or hover tags. Compare all other fields, not
-- just their hashes: distinct goals can have the same pretty-printed target.
private abbrev GoalKey := Option String × String × Array (Array String × String × Option String × Bool)

private def goalKey (g : CheckGoal) : GoalKey :=
  (g.userName, g.type, g.hyps.map fun h => (h.names, h.type, h.value, h.isAssumption))

-- Measure the fixed object syntax once using the wire encoder. The templates
-- already include empty array brackets and quotes around empty strings.
private def goalOverhead := (toJson ({
  userName := some "", type := "", hints := #[], hyps := #[] } : CheckGoal)).compress.utf8ByteSize
private def hypOverhead := (toJson ({
  names := #[], type := "", value := some "", isAssumption := true } : CheckHypothesis)).compress.utf8ByteSize

/-- Exact compact JSON length for a plain trace goal, without serializing the object. -/
def CheckGoal.traceBytes (g : CheckGoal) : Nat := Id.run do
  let escaped (s : String) := (Json.escape s).utf8ByteSize
  let optional (s : Option String) := (s.map escaped).getD 2 -- null instead of ""
  let mut bytes := goalOverhead + escaped g.type + optional g.userName + (g.hyps.size - 1)
  for h in g.hyps do
    bytes := bytes + hypOverhead + escaped h.type + optional h.value + (h.names.size - 1)
    if !h.isAssumption then bytes := bytes + 1 -- false instead of true
    for n in h.names do bytes := bytes + 2 + escaped n
  return bytes

private structure TraceBuilder where
  trace : ProofTrace := {}
  indices : Std.HashMap GoalKey Nat := {}
  bytes : Nat := 0
  dotBytes : Nat := 0
  dotAttempts : Nat := 0
  cache : TraceCache
  renderPlain : PlainRenderer

/-- Different snapshots can still render identically. Intern by value
    in first-use order and charge the byte budget only once per distinct goal. -/
private def internGoal (goal : CheckGoal) (b : TraceBuilder) : RequestM (Nat × TraceBuilder) := do
  let key := goalKey goal
  if let some idx := b.indices[key]? then return (idx, b)
  let idx := b.trace.goals.size
  let bytes := b.bytes + goal.traceBytes
  if bytes > 2097152 then throw <| RequestError.internalError "Goal trace too large"
  return (idx, { b with
    bytes
    indices := b.indices.insert key idx
    trace := { b.trace with goals := b.trace.goals.push goal } })

private def recordState (ci : ContextInfo) (mctx : MetavarContext) (ids : List MVarId)
    (b : TraceBuilder) : RequestM (Array Nat × TraceBuilder) := do
  if ids.isEmpty then return (#[], b)
  if ids.length > 64 then throw <| RequestError.internalError "Too many goals to trace"
  let ci := { ci with mctx }
  let mut b := b
  let mut result := #[]
  for id in ids do
    let cached := b.cache.find? ci id
    if let some (.recorded idx) := cached then
      result := result.push idx
      continue
    let goal ← if let some (.checked goal) := cached then pure goal else
      ci.runMetaM {} (b.renderPlain ci id)
    let (idx, next) ← internGoal goal b
    b := { next with cache := next.cache.insert ci id (.recorded idx) }
    result := result.push idx
  return (result, b)

/-- Only original tactic nodes, not generated macro steps, punctuation or sequence
    wrappers. Positions use the same relative lines and UTF-16 columns as diagnostics. -/
def proofTrace (tree : InfoTree) (text : FileMap) (first : Nat)
    (cache : TraceCache := {})
    (renderPlain : PlainRenderer := fun _ id => do
      return CheckGoal.ofInteractive (← goalToInteractive id false) #[])
    (methodCandidates : Array Name := #[]) :
    RequestM ProofTrace := do
  let relative := fun pos =>
    let p := text.utf8PosToLspPos pos
    (p.line - first, p.character)
  let b ← tree.foldInfoM (init := ({ cache, renderPlain } : TraceBuilder)) fun ci info b => do
    if let .ofCompletionInfo (.dot ti _) := info then
      -- Optional suggestions have a separate budget. A bad or oversized
      -- completion must never displace the cursor replay or affect a verdict.
      if b.dotBytes ≥ 65536 || b.dotAttempts ≥ 128 then return b
      let some pos := dotStart? text ti | return b
      if pos ≤ text.positions[first]! then return b
      let start := relative pos
      if b.trace.dots.any (·.start == start) then return b
      RequestM.checkCancelled
      let b := { b with dotAttempts := b.dotAttempts + 1 }
      try
        let some site ← ci.runMetaM ti.lctx (dotCompletion? ti.expr start methodCandidates)
          | return b
        let dotBytes := b.dotBytes + (toJson site).compress.utf8ByteSize + 1
        if dotBytes > 65536 then return b
        return { b with dotBytes, trace := { b.trace with dots := b.trace.dots.push site } }
      catch _ =>
        RequestM.checkCancelled
        return b
    let .ofTacticInfo ti := info | return b
    let stx := ti.stx
    unless stx.getHeadInfo matches .original .. do return b
    if stx.isOfKind ``Lean.Parser.Tactic.tacticSeq1Indented ||
       stx.isOfKind ``Lean.Parser.Tactic.tacticSeq || stx.isOfKind ``Lean.Parser.Tactic.tacticSeqBracketed ||
       stx.isOfKind nullKind || stx.isOfKind ``Lean.cdotTk || stx.isToken "]" || stx.isToken ";" then return b
    let some rg := stx.getRange? | return b
    if rg.start < text.positions[first]! || rg.start >= rg.stop then return b
    if b.trace.frames.size >= maxTraceFrames then throw <| RequestError.internalError "Too many tactics to trace"
    RequestM.checkCancelled
    -- A bullet is a focus marker. Keep its full range for nested inspection,
    -- but don't present its siblings or Lean's recovery as a tactic result.
    let bullet := stx.isOfKind ``Lean.cdot
    let ids := if bullet then ti.goalsBefore.take 1 else ti.goalsBefore
    let (before, b) ← recordState ci ti.mctxBefore ids b
    let (after, b) ← if bullet then pure (before, b) else recordState ci ti.mctxAfter ti.goalsAfter b
    let frame : TacticFrame := { start := relative rg.start, stop := relative rg.stop, before, after }
    return { b with trace := { b.trace with frames := b.trace.frames.push frame } }
  return b.trace
