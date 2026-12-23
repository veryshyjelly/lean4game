# Which zero goes first? · 44 seconds

[![Two rewrites in Zed, with the goal at the cursor shown in the Lean4Game terminal](intro.webp)](intro.mp4)

[Play locally](../../README.md#play-locally) · [Download the video](intro.mp4?raw=true)

In the [Natural Number Game, Tutorial 5](../../games/nng4/Game/Levels/Tutorial/L05add_zero.lean),
Lean asks you to prove this for any three natural numbers:

```lean
a + (b + 0) + (c + 0) = a + b + c
```

Both zeros can go. If you write `rw [add_zero]` just once, which one goes first?

## Walkthrough

| Time | On screen |
| --- | --- |
| 0:00 | Two zeros turn into two possible matches: `b + 0` on the left and `c + 0` on the right. |
| 0:04 | Zed shows the proof file. The **Goals** tab in the terminal shows what Lean wants you to prove. |
| 0:07 | Press `2` for **Inventory**, then `/`. Search for `+ 0` to find the theorem `add_zero` without knowing its name. |
| 0:11 | Press `Esc`, then `1` for **Goals**. Type `rw [add_zero]` in Zed. `rw` means rewrite using an equality. |
| 0:14 | Lean matches `b + 0` first. It becomes `b`, leaving `a + b + (c + 0) = a + b + c`. |
| 0:18 | Repeat the same rewrite. Now `c + 0` becomes `c`. Both sides read `a + b + c`. |
| 0:21 | Type `rfl` to close the equality and save. The terminal shows **Completed** and **No goals**. |
| 0:26 | Move the cursor between the two identical lines. **Goals** shows the expression before and after each rewrite. The proof stays complete. |
| 0:33 | Press `n` for [Tutorial 6](../../games/nng4/Game/Levels/Tutorial/L06add_zero2.lean). Can you make `c + 0` disappear **first**? Which letter goes after `add_zero`? |
| 0:38 | Start Docker, run the [one-line installer](../../README.md#play-locally), then run `lean4game open nng4` in a new terminal. |

## Try the proof

New players start at Tutorial 1. Run `lean4game` in a terminal in the game
workspace. At level 5, enter these lines below the comments in the `.leangame`
file and save:

```lean
rw [add_zero]
rw [add_zero]
rfl
```

You can also press `]` and `[` in the terminal to inspect the next and previous
tactics. Neither moving the cursor nor browsing the proof runs another check.

The [Natural Number Game](https://github.com/leanprover-community/nng4) is by
Kevin Buzzard and collaborators. Terminal views are cropped and typeset from a
local run. The editor, highlights and timing are animated. The video has
original music and sound effects, with no narration.
