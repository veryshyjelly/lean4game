import Game.Metadata


World "TutorialWorld"
Level 2

Title "The `rw` (rewrite) tactic"
TheoremTab "∈"
Introduction "
Next up is `rw` (short for rewrite). Rewriting is one of the most basic proof methods:
if two things are equal, you can swap one for the other.

For example, if `h : A = B` is in your local context (that is, a proof of `A = B`)
and your goal contains some `A`s, then `rw [h]` turns them all into `B`s.

Look at the local context: `A`, `B` and `C` are points of the plane `Ω`. We want to prove that if $A = B$
and $B = C$, then $A = C$.

Try writing a sequence of rewrite steps in your proof file.
"

variable {Ω : Type} --hide

/--
If A, B and C are points with A = B and B = C, then A = C.
-/
Statement (A B C: Ω) (h1 : A = B) (h2 : B = C) : A = C := by
  rw [h1]
  assumption


Conclusion
"
# Exploring your proof

Compare the goals before and after `rw [h1]` under **Proof Steps** in Chat.
Can you spot exactly where the goal changes?
"

NewTactic rw
