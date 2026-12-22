-- Import all worlds
import Game.Levels.Divisibility
import Game.Levels.Divisors
import Game.Levels.Congruence
import Game.Levels.ModArith
import Game.Levels.DivRules
import Game.Levels.GCD
import Game.Levels.LinCong
import Game.Levels.Problems

Title "Number Theory Game"

Introduction "
# Welcome to the Number Theory Game
#### An introduction to integer arithmetic and formal proofs.

In this game, we will explore the fascinating world of Number Theory.
We will start from the basic definition of divisibility and build our way up
to modular arithmetic and congruences.

Our ultimate goal is to understand how remainders work, how to safely manipulate
equations modulo $m$, prove the classic divisibility rules, and prove strong
results like the Chinese Remainder Theorem. We will do this by solving levels
with Lean theorem prover.

Start with **Divisibility Club** on the Map (`3`). In each level, write your proof in the
`.leangame` file and follow the goals in Chat (`1`). Open Inventory (`2`) for the tactics,
definitions and theorems you have unlocked.
"


Info "
*Game version: 1.0*

## About

This game was created to teach Number Theory using formal verification in Lean 4.
It introduces players to fundamental properties of integers, modular arithmetic,
and divisibility, translating classical pen-and-paper mathematics into rigorous code.

## Credits

* **Creator:** Konstantin Belyanin
* **Additional thanks:** Jon Eugster, Marcus Zibrowius, Ruslan Shvedov

## Resources

* [Game Source Code](https://github.com/k88-b/NumberTheoryGame)
* [Game Solutions](https://github.com/k88-b/NumberTheoryGame_solutions)
* The [Lean Zulip chat](https://leanprover.zulipchat.com/) forum

## Problems?

Please ask any questions about this game in the
[Lean Zulip chat](https://leanprover.zulipchat.com/) forum, for example in
the stream \"New Members\". The community will happily help. Note that
the Lean Zulip chat is a professional research forum.
Please use your full real name there, stay on topic, and be nice. If you're
looking for somewhere less formal then head on over to the [Lean Discord](https://discord.gg/WZ9bs9UCvx).

If you experience issues / bugs with the game's content, please open an
[issue at the Number Theory Game repo](https://github.com/k88-b/NumberTheoryGame/issues).
"

-- Dependency tree: Players must complete worlds in this order
Dependency Divisibility → Divisors
Dependency Divisors → Congruence
Dependency Congruence → GCD
Dependency GCD → LinCong
Dependency Congruence → ModArith
Dependency ModArith → DivRules
Dependency LinCong → Problems
Dependency DivRules → Problems

/-! Information to be displayed on the servers landing page. -/
Languages "en" "ru"
CaptionShort "An interactive introduction to Number Theory and modular arithmetic."
CaptionLong "In this game, you will learn the foundations of number theory.
Starting with basic divisibility, you will construct a full toolkit for
modular arithmetic (congruences) and prove theorems like a real mathematician."

CoverImage "images/cover.jpg"

MakeGame
