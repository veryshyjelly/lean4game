import Game.Metadata

World "HelloWorld"
Level 2

Title "Second Proof Fixture"
Introduction "Both sides add the same number `z`. How can you use `h : x = y` to make the two sides identical?"

Statement (x y z : Nat) (h : x = y) : x + z = y + z := by
  have g : x + z = y + z := by rw [h]
  exact g

NewTactic exact «have»