import Lean

open Lean Widget

namespace GameServer

private def unsolved (d : InteractiveDiagnostic) : Bool :=
  d.leanTags?.any (·.contains .unsolvedGoals)

/-- `Runner` appends a synthetic `done` with an empty range. Compute the verdict
    before hiding its diagnostic: the goals are displayed by the player. -/
def filterUnsolvedGoal (a : Array InteractiveDiagnostic) : Array InteractiveDiagnostic :=
  a.filter fun d => !(d.range.start == d.range.end && unsolved d)

/-- Lean recovers from an unfinished `by` by admitting its result and continuing
    with the enclosing tactic. At the end of a draft, show the block's actual
    remaining goals instead. Compare syntax tails, not lines: trailing comments
    don't close a block, but a subsequent tactic or a closing delimiter does. -/
def pendingBy? (snap : Server.Snapshots.Snapshot) (text : FileMap)
    (diags : Array InteractiveDiagnostic) : Option (Array InteractiveDiagnostic × Elab.GoalsAtResult) := do
  let stop ← snap.stx.getTailPos?
  let mut keep := #[]
  let mut innermost : Option String.Pos.Raw := none
  for d in diags do
    if unsolved d then
      let pos := text.lspPosToUtf8Pos d.range.start
      -- Nested blocks can all end at the same tactic. Their `by` tokens
      -- occur in source order, but their diagnostics need not.
      if (snap.stx.find? fun s =>
          s.getNumArgs == 2 && s[0].isToken "by" && s[0].getPos? == some pos &&
          s.getTailPos? == some stop).isSome then
        innermost := some (max (innermost.getD pos) pos)
        continue
    keep := keep.push d
  let pos ← innermost
  let [g] := snap.infoTree.goalsAt? text pos | none
  guard (g.tacticInfo.stx.isToken "by" && !g.tacticInfo.goalsAfter.isEmpty)
  return (keep, { g with useAfter := true })
