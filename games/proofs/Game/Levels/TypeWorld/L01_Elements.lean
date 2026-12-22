import Game.Metadata

World "TypeWorld"
Level 1

Title "Elements"

Introduction "An interactive theorem prover &mdash; in this case Lean &mdash; helps the user &mdash; this means you &mdash; keep track of the state of a proof or a mathematical construction.

Chat (`1`) shows your local context above the goal. The symbol `⊢` marks what you need to prove or construct.

The objects and assumptions together define the mathematical *context* for a given theorem or construction.

Here our context is given by a single type `A` with a hypothesized element `a : A`.

The goal is `⊢ A`, so we need to define an element of type `A`.

Write `assumption` in your proof file to use the assumed element. Check the result in Chat.

Here `assumption` is an example of a *tactic*, which is built into Lean. You can find this in Inventory (`2`)."

/-- Under the hypothesis that we have a type `A` and an element `a : A`, we may define an element of `A`.-/
Statement {A : Type} (a : A) : A := by
  Hint (hidden := true) "Type `assumption` to tell Lean to use the assumed element of `A` to define an element of `A`."
  assumption

Conclusion "In the next level, we will learn about elements of propositions."

/-- The `assumption` tactic tries to solve the main goal using a hypothesis of compatible type, or else fails. -/
TacticDoc assumption

NewTactic assumption
