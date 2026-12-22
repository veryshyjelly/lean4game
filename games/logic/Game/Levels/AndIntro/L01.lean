import Game.Metadata

open GameLogic

World "AndIntro"
Level 1
Title "Exactly! It's in the premise"

NewTactic exact
NewDefinition GameLogic.AsciiTable
OnlyTactic exact
TheoremTab "∧"

Introduction "
# Introduction
You've made a todo list, so you've begun to plan your party.
## Proposition Key:
`P` — You're **P**lanning a party
## Assumptions
`todo_list : P` — Can be read as “The `todo_list` is evidence that you're `P`lanning a party”
# The Exact Tactic
The Exact tactic is — for now — the means through which you give the game your answer. It's your way of declaring that you're done. In this level, you're just going to be using one of the assumptions directly, but as you learn how to form expressions the `exact` tactic will accept those too.\\
\\
The input will look like `exact e` where `e` is an expression the game will accept for the current Goal.\\
\\
⋆Spoilers!⋆ If you enter “`exact todo_list`,” you will have completed this level.

# Become Familiar with the User Interface!

# Proof State
Chat (`1`) shows the objects and assumptions in your local context, followed by the goal after `⊢`.
## 1. Objects:
In this level, you'll notice that there is only one proposition. `P : Prop` is the game's way of telling you that it knows that `P` is a proposition. You can check out the **Proposition Key** above to learn what it's denoting in this level if you're interested.
## 2. Assumptions:
Most levels will give you some starting assumptions that take the form of evidence for some propositions. The shorthand for a proposition traditionally starts with a capital letter and the shorthand for evidence traditionally starts with a lowercase letter.
## 3. Goal:
The goal is always a proposition that you want to exhibit some evidence for. In this level, one of your assumptions already contains evidence for the goal. That will certainly not always be the case.
# Inventory
Open Inventory (`2`) and press Enter on a tactic, definition or theorem to read its documentation.
"

/-- Exhibit evidence that you're planning a party. -/
Statement (P : Prop)(todo_list : P) : P := by
  exact todo_list

Conclusion "
Congratulations, not only have you started your todo list, you've learned how to exhibit the list as evidence that you've started planning the party.
"
