# Your first Lean proof · 30 seconds

[Watch or download the video](intro.mp4) · [Install Lean4Game](../../README.md#play-locally)

The terminal panels are from a local ARM64 run of Lean4Game against the
[Natural Number Game](https://github.com/leanprover-community/nng4) tutorial by
Kevin Buzzard and collaborators. The captions, animated typing and original
sound cues illustrate the steps; the cuts are not a verification benchmark.
There is no spoken audio.

| Time | Walkthrough |
| --- | --- |
| 0:00 | Can you prove `37 * x + q = 37 * x + q`? |
| 0:03 | Run `lean4game open nng4` and run `lean4game` in the game terminal. |
| 0:06 | The goal is an equality. Both sides are identical, whatever the natural numbers `x` and `q` are. |
| 0:09 | Press `2` for Inventory. Press Enter to read about `rfl`, the tactic for reflexivity. |
| 0:14 | In the first `.leangame` file, enter `rfl` under the question and save. |
| 0:17 | Lean reports no remaining goals. The terminal marks level 1 complete. |
| 0:20 | Press `3` for Map and Enter to see your Tutorial progress. Level 2 is open. |
| 0:24 | The next challenge is rewriting. Given `h : y = x + 7`, how can you replace `y` in the goal? |
| 0:27 | Run 12 games on your own Docker server and play in the editor and terminal. |
