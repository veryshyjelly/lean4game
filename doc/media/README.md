# Does order matter? · 40 seconds

https://github.com/user-attachments/assets/734ee1b2-f0f9-431a-95f2-4a5555c83c6b

[Play locally](../../README.md#play-locally)

Two dots and three dots make five, whichever group comes first. Can you prove
that swapping **any** two natural numbers leaves their sum unchanged?

## Walkthrough

| Time | On screen |
| --- | --- |
| 0:00 | The groups trade places: `2 + 3 = 3 + 2`. Replace the numbers with `a` and `b`. |
| 0:05 | In the Natural Number Game, Addition level 3 asks you to prove `a + b = b + a`. Zed shows the proof file on the left. The terminal shows the goal on the right. |
| 0:07 | Press `2` for Inventory. The `induction` tactic lets you prove a starting case and a step. |
| 0:10 | Back in Chat, enter `induction b with d hd` in the editor. Lean gives you two cases: zero and the number after `d`. |
| 0:14 | For zero, rewrite `a + 0` and `0 + a`. Both sides become `a`. |
| 0:18 | `succ d` means the number after `d`. Rewrite both sides to get `succ (a + d) = succ (d + a)`. |
| 0:22 | The induction hypothesis `hd` says `a + d = d + a`. The animation traces those two sums into the goal. Equal numbers have equal successors. |
| 0:28 | Rewrite with `hd`. Lean reports **No goals**. The game unlocks `add_comm` for later proofs. |
| 0:32 | Press `3` for Map. Addition shows three of five levels complete. Open the world to see the next challenge: does grouping change the sum? |
| 0:36 | After setup, run `lean4game open nng4`. New players start in the Tutorial. |

## Try the proof

In [Addition level 3](../../games/nng4/Game/Levels/Addition/L03add_comm.lean),
enter these four lines below the comments in the `.leangame` file:

```lean
induction b with d hd
rw [add_zero, zero_add] <;> rfl
rw [add_succ, succ_add]
rw [hd] <;> rfl
```

The terminal views use a local Lean4Game run of the
[Natural Number Game](https://github.com/leanprover-community/nng4) by Kevin
Buzzard and collaborators. The editor, typing and highlights are animated;
the terminal history is cropped for readability. Timing is illustrative.
The soundtrack is original music and sound effects, with no narration.
