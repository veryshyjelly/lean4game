import GameServer.CheckProof.Trace

open Lean GameServer

-- Keep the trace limit in sync with Lean's JSON encoder, including nulls,
-- commas, control characters and non-ASCII variable names.
private def emptyGoal : CheckGoal := { userName := none, type := "", hints := #[], hyps := #[] }
private def hyp : CheckHypothesis := { names := #[], type := "ℤ", value := none, isAssumption := true }
private def matchesWire (g : CheckGoal) : Bool :=
  g.traceBytes == (toJson g).compress.utf8ByteSize

#guard matchesWire emptyGoal
#guard matchesWire { emptyGoal with hyps := #[hyp] }
#guard matchesWire { emptyGoal with
  userName := some "case.α", type := "x = \"a\\b\"\n⊢ True"
  hyps := #[hyp, { hyp with names := #["x", "𝕏"], value := some "\t\r", isAssumption := false }] }

-- Theorems and hypotheses may hide their conjunction behind game notation
-- (for example Number Theory's IsGCD). Use the type, not rendered text.
def BothFacts : Prop := (True ∧ True) ∧ True
theorem bothFacts : BothFacts := ⟨⟨trivial, trivial⟩, trivial⟩

run_meta do
  let some site ← dotCompletion? (mkConst ``bothFacts) (0, 0) #[``And.intro]
    | throwError "expected fields on a theorem with a reducible conclusion"
  unless site.receiver == some "bothFacts" && site.members == #["And.left", "And.right"] do
    throwError "unexpected projections: {site.members}"
  Meta.withLocalDeclD `h (mkConst ``BothFacts) fun h => do
    let some localSite ← dotCompletion? h (0, 0) #[] | throwError "missing local fields"
    unless localSite.receiver.isNone && localSite.members == site.members do
      throwError "inconsistent projections for a local hypothesis"
