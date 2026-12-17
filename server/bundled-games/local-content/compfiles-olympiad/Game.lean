import Game.Levels.Inequalities
import Game.Levels.NumberTheory
import Game.Levels.PrimePatterns
import Game.Levels.CyclicBounds
import Game.Levels.SquaredGaps
import Game.Levels.FunctionBounds
import Game.Levels.Divisibility
import Game.Levels.ProductBounds
import Game.Levels.EqualityCases
import Game.Levels.FiniteSums
import Game.Levels.FloorBounds
import Game.Levels.LinearSystems
import Game.Levels.OlympiadFoundations
import Game.Levels.OlympiadMethods
import Game.Levels.OlympiadStructures
import Game.Levels.DiscreteStructures
import Game.Levels.CountingAndRecurrences
import Game.Levels.CompetitionArguments
import Game.Levels.RootsAndCongruences
import Game.Levels.ReciprocalSums
import Game.Levels.PolynomialSymmetries
import Game.Levels.DivisorCounting
import Game.Levels.TriangleAngles
import Game.Levels.InfiniteDescent
import Game.Levels.AcuteTriangles
import Game.Levels.UsaOlympiadProofs
import Game.Levels.UsaOlympiadArguments
import Game.Levels.UsaOlympiadMethods
import Game.Levels.OlympiadConstructions
import Game.Levels.OlympiadSequences
import Game.Levels.OlympiadIdentities

Title "Compfiles Olympiad"
Introduction "Prove olympiad results in Lean. Start with guided warm-ups in Inequalities and Number Theory, or choose a standalone challenge world."
Conclusion "You have completed the available olympiad challenges."
Info "This game uses Mathlib and adapts problems from [Compfiles](https://github.com/dwrensha/compfiles/tree/d5377252e05b2a66b3d79974987dbe04e153f588). See `CREDITS.md` in the game sources."
Languages "en"
CaptionShort "Practice olympiad mathematics in Lean."
CaptionLong "Build up to olympiad proofs through guided warm-ups, or explore standalone challenge worlds."

Dependency Inequalities → NumberTheory

MakeGame
