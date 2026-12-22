# Introduction to Program Verification

A [Lean 4 Game Server](https://github.com/leanprover-community/lean4game) game that teaches
program verification using [CSlib](https://github.com/leanprover/cslib) abstractions.

Players model programs as state machines, learn to write specifications that describe intended
behavior, prove invariants across executions, and verify a complete sorting implementation. An
optional branch covers refinement, simulation and bisimulation.

## Audience and prerequisites

Programmers comfortable with functions, branches, recursion and lists. **No** prior
formal-methods, automata or CSlib knowledge is assumed. Some basic Lean tactic experience
helps — `intro`, `exact`, `rw`, `simp`, and elementary induction.

## The world tree

```
Behavior ──▶ Specification ──▶ Properties ──┬──▶ Verification   (core capstone)
                                            └──▶ Refinement     (optional branch)
```

The core path is Behavior → Specification → Properties → Verification. Refinement opens as
soon as transition systems have been taught in Properties, and nothing in the core path
depends on it.

**48 levels**: 8 in Behavior, 8 in Specification, 10 in Properties, 12 in Verification and 10
in Refinement. The edges above are the ones `MakeGame` generates, which is not quite the same
thing as the ones `Game.lean` declares — `MakeGame` also derives an edge whenever a level uses
an inventory item introduced in another world, so introducing an elementary tactic late can
silently reroute the tree.

## Playing and testing this bundle

Follow the [Lean4Game quick start](../../README.md), then run `lean4game open verify`.
The [catalog](../../catalog/games.json) records the source and dependency profile.

From the Lean4Game repository root, run `docker compose run --rm --build checks`
to test the shared checker, CLI, and editor with TestGame. This does not play all
48 levels. The [ARM64 catalog build](../../doc/development.md#arm64-community-catalog)
compiles the game and CI exercises the native server with a level from each game.

## Authoring constraints

Every tactic and theorem a reference proof types should be declared in the inventory
(`NewTactic` / `NewTheorem`) and documented (`TacticDoc` / `TheoremDoc`).
[`test/Shortcuts.lean`](test/Shortcuts.lean) contains a separate Lean audit of whether
simple automation would trivialize the exercises. It is not a test of inventory access.

Every `TheoremDoc` and `DefinitionDoc` names its category with `in "…"`. Both use the
same five categories — *States & Transitions*, *Specifications*, *Invariants*,
*Algorithms & Data*, *Refinement & Equivalence* — so a concept and the facts about
it are filed together.

## Images

All diagrams in `images/` are original SVGs written for this game and are covered by the
repository's licence. Text-bearing diagrams ship as `images/en/…` and `images/zh/…` pairs with
identical geometry.

The landing-page cover, `images/cover.png`, was created for this game with the help of AI
image tools and is not based on any existing image. It is distributed under the repository's
licence.

## Acknowledgements

The initial implementation was developed with the assistance of [Argus](https://argusbot.cn),
an AI agent framework.

## Licence

See [`LICENSE`](LICENSE).
