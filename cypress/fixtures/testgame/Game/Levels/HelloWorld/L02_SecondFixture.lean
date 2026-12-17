import Game.Metadata

World "HelloWorld"
Level 2

Title "Second Proof Fixture"

Statement (x y z : Nat) (h : x = y) : x + z = y + z := by
  have g : x + z = y + z := by rw [h]
  exact g

NewTactic exact «have»