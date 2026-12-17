import Game.Metadata

World "HelloWorld"
Level 1

Title "Proof API Fixture"
Introduction "A proof with hypotheses and hints for API tests."

variable (x y : Nat)

Statement MyLevel1 (h : x = 2) (g : y = 4) : x + x = y := by
  Hint "You can either start using `{h}` or `{g}`."
  Branch
    rw [g]
    Hint "Maybe you should use `{h}` now."
    rw [h]
  rw [h]
  Hint "You should use `{g}` now."
  Hint (hidden := true) "Hidden Hint 1"
  Hint (hidden := true) "Hidden Hint 2"
  rw [g]

Conclusion "Proof fixture complete."

NewDefinition Eq Add
NewTactic rw rfl
NewHiddenTactic simp
NewTheorem Nat.add_comm