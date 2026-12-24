/-
Adapted from `Lean.Elab.InfoTree.goalsAt?` in Lean 4.36, Elab/InfoTree/Util.lean.
Copyright (c) 2021 Wojciech Nawrocki. All rights reserved.
Released under Apache 2.0 license as described in `licenses/LICENSE_LEAN4_APACHE`.

Modification: resolve sorted step boundaries in one bottom-up walk instead of
traversing the entire information tree once for each cursor position.
-/
import Lean

open Lean Elab

namespace GameServer

private def lowerBound (ps : Array String.Pos.Raw) (p : String.Pos.Raw) : Nat := Id.run do
  let mut lo := 0
  let mut hi := ps.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if ps[mid]! < p then lo := mid + 1 else hi := mid
  return lo

-- Ignore term-nested proofs and macro expansions of the same tactic, as in Lean.
private partial def hasNestedTactic (pos tailPos hover : String.Pos.Raw) : InfoTree → Bool
  | .node i@(.ofTacticInfo _) cs => Id.run do
    if let `(by $_) := i.stx then return false
    if let (some start, some stop) := (i.pos?, i.tailPos?) then
      if stop > hover && (start, stop) != (pos, tailPos) then return true
    return cs.any (hasNestedTactic pos tailPos hover)
  | .node (.ofMacroExpansionInfo _) cs => cs.any (hasNestedTactic pos tailPos hover)
  | _ => false

-- Siblings may overlap. Keep their original order for each query; in particular
-- priority must only be applied at the root, not before enclosing tactics run.
private def groupResults (children : List (Nat × List GoalsAtResult)) := Id.run do
  let mut groups : Std.HashMap Nat (List GoalsAtResult) := {}
  for (k, gs) in children.reverse do
    groups := groups.insert k (gs ++ groups.getD k [])
  return groups

/-- Equivalent to mapping `InfoTree.goalsAt?` over nondecreasing positions. -/
def goalsAtPositions (tree : InfoTree) (text : FileMap) (ps : Array String.Pos.Raw) :
    Array (List GoalsAtResult) := Id.run do
  if ps.size ≤ 1 then return ps.map (tree.goalsAt? text)
  let cols := ps.map fun p => (text.toPosition p).column
  let results := tree.collectNodesBottomUp fun ctx i cs children => Id.run do
    let .ofTacticInfo ti := i | return children
    let (some pos, some tailPos) := (i.pos?, i.tailPos?) | return children
    let col := (text.toPosition pos).column
    -- A hanging `by` takes its indentation from the enclosing tactic, even if
    -- the parent's own source range doesn't cover this position.
    let mut groups := (groupResults children).map fun k gs => gs.map fun g =>
      if g.hangingBy then { g with hangingBy := false, indented := cols[k]! ≤ col } else g
    let trail := i.stx.getTrailingSize
    let stop := tailPos.byteIdx + trail
    let atEOF := stop == text.source.rawEndPos.byteIdx
    for k in [lowerBound ps pos : ps.size] do
      let hover := ps[k]!
      if !atEOF && hover.byteIdx ≥ tailPos.byteIdx + max 1 trail then break
      let gs := groups.getD k []
      if gs.isEmpty || hover ≥ tailPos && gs.all (·.indented) then
        groups := groups.insert k [{
          ctxInfo := ctx, tacticInfo := ti
          useAfter := hover > pos && !cs.any (hasNestedTactic pos tailPos hover)
          indented := col > cols[k]!
          hangingBy := i.stx.isToken "by" || i.stx.getNumArgs == 2 && i.stx[0].isToken "by"
          priority := if hover.byteIdx == stop then 0 else 1 }]
    return groups.toList
  let groups := groupResults results
  return ps.mapIdx fun k _ =>
    let gs := groups.getD k []
    let priority := (gs.map (·.priority)).max?
    gs.filter (some ·.priority == priority)
