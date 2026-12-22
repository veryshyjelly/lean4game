import Game.Levels.ImplicationWorld.L06_ProvingImpliedAssumption

World "ImplicationWorld"
Level 7

Title "Proving Assumed Implication"

Introduction "There are two ways to prove that `P ⇒ Q` under the assumption given below. Can you find them both?

To try another approach, edit the proof in your `.leangame` file. You can undo the change in your editor."


/-- If `P ⇒ Q` is true, then `P ⇒ Q` is true. -/
Statement {P Q : Prop} (h : P → Q) : P → Q := by
  Hint (hidden := true) "Which sentences can be used to prove `{P} ⇒ {Q}` with our given assumptions?"
  Branch
    Assume p : P
    Hint (hidden := true) "Now the goal is to prove `{Q}` using the hypotheses `{h} : {P} ⇒ {Q}` and `{p} : {P}`. Is this a problem we have seen before?"
    We apply h
    We conclude by p
  We conclude by h

Conclusion "The lesson of this level is to pay attention to the big picture, namely what exactly you are being asked to prove under what hypotheses."
