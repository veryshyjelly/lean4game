import Game.Metadata

variable {Ω : Type} --hide

World "TutorialWorld"
Level 1
TheoremTab "∈"
Title "The assumption tactic"

Introduction "The first tactic you'll learn is `assumption`.

Here we assume that $A=B$, that $C=D$ and that $B=C$, and we want to prove that
$B=C$. Of course it's true: we're assuming it!

In Chat (`1`), the local context lists the points `A`, `B`, `C`, `D` in the plane `Ω`
and the hypotheses `h₁`, `h₂`, `h₃`.
Below them is the *Goal*, which here is `B = C`.

`assumption` works when your goal is exactly one of your hypotheses. Here `h₃` says $B = C$,
which is precisely what we want, so you win by typing `assumption`.
"


/-- If $A = B$, $C = D$ and $B = C$, then $B = C$. -/
Statement (A B C D : Ω) (h₁ : A = B) (h₂ : C = D) (h₃ : B = C) : B = C := by
  Hint "Type `assumption` and you're done with this level!"
  assumption

Conclusion "Great! Now let's move on to the next level..."


NewTactic assumption
NewDefinition UnicodeTable
