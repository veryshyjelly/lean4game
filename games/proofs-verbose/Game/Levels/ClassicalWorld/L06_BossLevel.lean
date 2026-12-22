import Game.Levels.ClassicalWorld.L05_NegatingImplication

World "ClassicalWorld"
Level 6

Title "Boss Level"

Introduction "In Negation World, we proved that for any proposition `P`: `P ∨ ¬ P ⇒ (¬ ¬ P ⇒ P)`

In other words, we showed that the law of excluded middle implies double negation elimination.

We now show that converse: that double negation elimination implies the law of excluded middle. More
precisely, if we assume that `¬ ¬ P ⇒ P` for all propositions `P`, then we can show that `P ∨ ¬ P` for
all propositions `P`.

While the proof will feel like an application of classical logic, using the strategy of proof by contradiction, in
fact the proof can be understood as a proof in constructive mathematics.

This is because we are arguing under the assumption that double negation elimination holds, which means
we are working in a setting where the strategy of proof by contradiction applies.

You can solve this level immediately with `We conclude by Classical.em P` &mdash; evading the boss &mdash; but try starting with `Assume for contradiction nlem : ¬ (P ∨ ¬ P)` instead and see if you can argue without appealing to the law of excluded middle.

You might wish to prove a few lemmas in the middle of this proof. We have seen that this can be done by writing `Claim np : ¬ P from ?` if you can supply the full proof in place of the `?`, for instance `fun p ↦ nlem (Or.inl p)`.

Alternatively, write `Claim np : ¬ P by` and indent the following lines to prove `¬ P`.
"

section
open Classical

/-- In classical logic, for any proposition `P`, `P` is true or `¬ P` is true. -/
Statement {P : Prop} : P ∨ ¬ P := by
  Assume for contradiction nlem : ¬ (P ∨ ¬ P)
  Claim np : ¬ P from fun p ↦ nlem (Or.inl p)
  Claim nnp : ¬ ¬ P from fun np ↦ nlem (Or.inr np)
  We conclude by nnp applied to np

end

Conclusion "After proving the local lemma, return to the original indentation to continue the main proof. Next, head to Equality World to explore mathematical equality."
