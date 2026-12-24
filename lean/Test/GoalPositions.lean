import GameServer.CheckProof.GoalPositions

open Lean Elab Command GameServer

-- Check the actual nodes in order, not just their pretty-printed targets.
private def sameSelection (a b : GoalsAtResult) : Bool :=
  (unsafe ptrEq a.tacticInfo b.tacticInfo && ptrEq a.ctxInfo.mctx b.ctxInfo.mctx) &&
    a.useAfter == b.useAfter && a.priority == b.priority &&
    a.hangingBy == b.hangingBy && a.indented == b.indented

elab "#compareGoals " cmd:command : command => withEnableInfoTree true do
  elabCommand cmd
  let text ← getFileMap
  let mut pos := cmd.raw.getPos?.get!
  let mut ps := #[pos] -- duplicate the first boundary too
  while pos < text.source.rawEndPos do
    ps := ps.push pos
    pos := pos.next text.source
  ps := ps.push pos
  let mut found := false
  for tree in (← getInfoState).substituteLazy.get.trees do
    let actual := goalsAtPositions tree text ps
    unless actual.size == ps.size do throwError "missing positions"
    for p in ps, results in actual do
      let expected := tree.goalsAt? text p
      found := found || !expected.isEmpty
      unless expected.length == results.length && (expected.zip results).all (fun (a,b) => sameSelection a b) do
        throwError "wrong goal selection at byte {p.byteIdx}"
  unless found do throwError "test proof did not produce tactic info"

-- Unicode, expansion nodes, nesting, hanging `by`, dedents, trailing
-- comments, overlapping ranges and EOF all affect Lean's cursor heuristics.
#compareGoals example (α : Type) (x y : α) (h : x = y) : x = y ∧ y = x := by
  constructor
  · have p : x = y := by
      exact h -- keep this comment
    exact (by exact p)
  · first | assumption | symm; exact h
