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
