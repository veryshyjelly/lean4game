import GameServer.CheckProof.CheckResult
import GameServer.Lean.InteractiveGoal

open Lean Server Elab

namespace GameServer

private structure TraceBuilder where
  trace : ProofTrace := {}
  indices : Std.HashMap String Nat := {}
  bytes : Nat := 0

/-- Intern the rendered goals, not metavariable IDs: the same ID can have a different
    presentation in another metavariable context. Don't compute hints or hovers here. -/
private def recordState (ci : ContextInfo) (mctx : MetavarContext) (ids : List MVarId)
    (b : TraceBuilder) : RequestM (Array Nat × TraceBuilder) := do
  if ids.isEmpty then return (#[], b)
  if ids.length > 64 then throw <| RequestError.internalError "Too many goals to trace"
  let goals ← { ci with mctx }.runMetaM {} do
    ids.toArray.mapM fun id => do
      return CheckGoal.ofInteractive (← goalToInteractive id (tagged := false)) #[]
  let mut b := b
  let mut result := #[]
  for goal in goals do
    let key := (toJson goal).compress
    if let some idx := b.indices[key]? then
      result := result.push idx
    else
      let idx := b.trace.goals.size
      let bytes := b.bytes + key.utf8ByteSize
      if bytes > 2097152 then throw <| RequestError.internalError "Goal trace too large"
      b := { bytes, indices := b.indices.insert key idx,
             trace := { b.trace with goals := b.trace.goals.push goal } }
      result := result.push idx
  return (result, b)

/-- Only original tactic nodes, not generated macro steps, punctuation or sequence
    wrappers. Positions use the same relative lines and UTF-16 columns as diagnostics. -/
def proofTrace (tree : InfoTree) (text : FileMap) (first : Nat) : RequestM ProofTrace := do
  let relative := fun pos =>
    let p := text.utf8PosToLspPos pos
    (p.line - first, p.character)
  let b ← tree.foldInfoM (init := ({} : TraceBuilder)) fun ci info b => do
    let .ofTacticInfo ti := info | return b
    let stx := ti.stx
    unless stx.getHeadInfo matches .original .. do return b
    if stx.isOfKind ``Lean.Parser.Tactic.tacticSeq1Indented ||
       stx.isOfKind ``Lean.Parser.Tactic.tacticSeq || stx.isOfKind ``Lean.Parser.Tactic.tacticSeqBracketed ||
       stx.isOfKind nullKind || stx.isToken "·" || stx.isToken "]" || stx.isToken ";" then return b
    let some rg := stx.getRange? | return b
    if rg.start < text.positions[first]! || rg.start >= rg.stop then return b
    if b.trace.frames.size >= 512 then throw <| RequestError.internalError "Too many tactics to trace"
    let (before, b) ← recordState ci ti.mctxBefore ti.goalsBefore b
    let (after, b) ← recordState ci ti.mctxAfter ti.goalsAfter b
    let frame : TacticFrame := { start := relative rg.start, stop := relative rg.stop, before, after }
    return { b with trace := { b.trace with frames := b.trace.frames.push frame } }
  return b.trace
