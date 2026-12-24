import GameServer.CheckProof.CheckResult
import GameServer.Lean.InteractiveGoal

open Lean Elab

namespace GameServer

/-- Plain output only. The caller still evaluates hints in the current context. -/
abbrev PlainRenderer := ContextInfo → MVarId → MetaM CheckGoal

/-- The level environment *before* Runner is shared by Lean across tactic edits.
    The header also captures inventory and difficulty. -/
structure RenderScope where
  uri : Lsp.DocumentUri
  header : String
  base : Environment

private def RenderScope.matches (a b : RenderScope) : Bool :=
  (unsafe ptrEq a.base b.base) && a.uri == b.uri && a.header == b.header

-- Do not keep a file map, async command environment, InfoTree or RPC objects.
private structure Rendering where
  mctx : MetavarContext
  constants : PHashMap Name Nat
  changes : DeclChangeLog
  opts : Options
  ns : Name
  opens : List OpenDecl
  ngen : NameGenerator
  goal : CheckGoal
  bytes : Nat

private def textBytes (g : CheckGoal) : Nat := Id.run do
  let mut n := g.type.utf8ByteSize + (g.userName.getD "").utf8ByteSize
  for h in g.hyps do
    n := n + h.type.utf8ByteSize + (h.value.getD "").utf8ByteSize
    for name in h.names do n := n + name.utf8ByteSize
  return n

private def Rendering.save (ci : ContextInfo) (goal : CheckGoal) : Rendering :=
  ⟨ci.mctx, ci.env.constAddedGens, ci.env.declChangeLog, ci.options, ci.currNamespace,
   ci.openDecls, ci.ngen, goal, textBytes goal⟩

-- `MVarId`s repeat after edits. Require the actual saved assignment context,
-- not an equal ID, syntax range or printed target. The async declaration gets
-- a fresh Environment wrapper even on reuse; compare its persistent maps.
private def Rendering.matches (r : Rendering) (ci : ContextInfo) (id : MVarId) : Bool := Id.run do
  unless (unsafe ptrEq r.mctx ci.mctx && ptrEq r.constants ci.env.constAddedGens &&
      ptrEq r.changes ci.env.declChangeLog) && r.ns == ci.currNamespace &&
      r.opens == ci.openDecls && r.opts == ci.options && r.ngen.namePrefix == ci.ngen.namePrefix do
    return false
  -- The suffix can advance the command's fresh-name counter. Only ignore that
  -- difference for goals with no metavariables in their displayed expressions.
  if r.ngen.idx == ci.ngen.idx then return true
  let some d := ci.mctx.findDecl? id | return false
  return !d.type.hasMVar && !d.lctx.any (fun h => h.type.hasMVar || h.value?.any (·.hasMVar))

private structure Renderings where
  entries : Std.HashMap MVarId Rendering := {}
  bytes : Nat := 0

private def Renderings.add (rs : Renderings) (id : MVarId) (r : Rendering) : Renderings :=
  -- Repeated IDs (e.g. `skip` or the same goal in several frames) occupy one
  -- slot. Limit both the number of retained snapshots and the UTF-8 text.
  let replaced := rs.entries[id]?
  let bytes := rs.bytes - (replaced.map (·.bytes)).getD 0 + r.bytes
  if (rs.entries.size ≥ 512 && replaced.isNone) || bytes > 2097152 then rs
  else ⟨rs.entries.insert id r, bytes⟩

-- One previous plain check per file worker. Readers use immutable snapshots;
-- the only shared writes are whole replacements, never partial renderings.
private initialize previous : Std.Mutex (Option (RenderScope × Renderings)) ← Std.Mutex.new none

/-- Collect only states used in this check, publishing them after success. -/
def prepareRenderer (scope? : Option RenderScope) (render : MVarId → MetaM InteractiveGoal) :
    BaseIO (PlainRenderer × BaseIO Unit) := do
  let fresh : PlainRenderer := fun _ id => do return CheckGoal.ofInteractive (← render id) #[]
  let some scope := scope? | return (fresh, pure ())
  let old ← previous.atomically do
    if let some (key, rs) ← get then
      if scope.matches key then return rs
    return ({} : Renderings)
  let next ← IO.mkRef ({} : Renderings)
  let cached : PlainRenderer := fun ci id => do
    if ci.env.trackedGen != scope.base.trackedGen then return ← fresh ci id
    if let some r := old.entries[id]? then
      if r.matches ci id then
        next.modify (·.add id r)
        return r.goal
    let goal ← fresh ci id
    next.modify (·.add id (Rendering.save ci goal))
    return goal
  let publish := do
    let rs ← next.get
    previous.atomically (set (some (scope, rs)))
  return (cached, publish)
