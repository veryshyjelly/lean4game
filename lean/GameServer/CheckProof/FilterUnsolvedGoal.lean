import Lean

open Lean Widget

namespace GameServer

private def unsolved (d : InteractiveDiagnostic) : Bool :=
  d.leanTags?.any (·.contains .unsolvedGoals)

/-- `Runner` appends a synthetic `done` with an empty range. Compute the verdict
    before hiding its diagnostic: the goals are displayed by the player. -/
def filterUnsolvedGoal (a : Array InteractiveDiagnostic) : Array InteractiveDiagnostic :=
  a.filter fun d => !(d.range.start == d.range.end && unsolved d)

/-- Lean recovers from unfinished `by` and `·` blocks by admitting goals and
    continuing outside the block. Only replace that recovery state at the end of
    a draft. Comments don't close a block, but a sibling or delimiter does. -/
def pendingBlock? (snap : Server.Snapshots.Snapshot) (text : FileMap)
    (diags : Array InteractiveDiagnostic) : Option (Array InteractiveDiagnostic × Elab.GoalsAtResult) := do
  let stop ← snap.stx.getTailPos?
  let mut keep := #[]
  let mut innermost : Option (String.Pos.Raw × Syntax) := none
  for d in diags do
    if unsolved d then
      let pos := text.lspPosToUtf8Pos d.range.start
      -- Nested blocks can share a tail; diagnostics need not be in source order.
      if let some block := snap.stx.find? fun s =>
          s.getNumArgs == 2 && (s[0].isToken "by" || s.isOfKind ``Lean.cdot) &&
          s[0].getPos? == some pos && s.getTailPos? == some stop then
        if innermost.all (fun (prev, _) => prev < pos) then
          innermost := some (pos, block)
        continue
    keep := keep.push d
  let (_, block) ← innermost
  -- `by` records the final state on its token. `·` records only the initial
  -- focus there; its tactic sequence ends just before Lean checks for closure.
  let target := if block.isOfKind ``Lean.cdot && block[1].getPos?.isSome then block[1] else block[0]
  -- Incremental snapshots can retain the old trailing comments. Match the
  -- syntax and token ranges, not the surrounding whitespace.
  let [g] := snap.infoTree.foldInfo (init := ([] : List Elab.GoalsAtResult)) fun ci info gs => Id.run do
    let .ofTacticInfo ti := info | return gs
    unless ti.stx.structRangeEq target do return gs
    return { ctxInfo := ci, tacticInfo := ti, useAfter := true, indented := false, priority := 1 } :: gs
    | none
  guard (!g.tacticInfo.goalsAfter.isEmpty)
  return (keep, g)
