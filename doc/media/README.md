# Resonance · 60 seconds

[![Blue and amber clocks split into two goals as the player proves the Chinese Remainder Theorem in Lean](intro.webp)](intro.mp4)

[Play locally](../../README.md#play-locally) · [Download the film](intro.mp4?raw=true) · [Still image](intro.png)

A blue light flashes every five seconds, starting at second 2. An amber light
flashes every seven seconds, starting at second 3. They first flash together
at second 17. **If you change when each light starts, will they still meet?**

## Transcript

| Time | On screen and in the soundtrack |
| --- | --- |
| 0:00 | A glassy pulse marks the blue ring. A lower metallic note answers from the amber ring. |
| 0:04 | Blue flashes at 2, 7, 12, **17**. Amber flashes at 3, 10, **17**. The two notes sound together. |
| 0:09 | Shift the first blue flash from 2 to 1 and the first amber flash from 3 to 4. The rings tilt apart. Will they still flash together? |
| 0:12 | The Chinese Remainder Theorem. Lean4Game / Number Theory. |
| 0:16 | In Zed, the player uses Bézout’s identity `m * u + n * v = 1` to construct a candidate time `a * n * v + b * m * u`. The terminal shows the goal. |
| 0:21 | `constructor` splits the proof. The rings and their sounds separate. The candidate must leave remainder `a` modulo `m` and remainder `b` modulo `n`. |
| 0:27 | The player proves the first congruence. Only the second goal remains. |
| 0:32 | The same argument with the roles reversed closes the second goal. The terminal reads **Completed** and **No goals**. |
| 0:37 | The full proof appears. The cursor moves back to line 13. In **Goals**, `rw [h_eq, huv]` replaces `m * u + n * v` with `1`, leaving a term `a * (1 - 1)`. |
| 0:47 | On line 14, `ring` closes the equality. The proof stays complete during inspection. |
| 0:50 | Blue: 1, 6, **11**. Amber: 4, **11**. Both tones sound at the new meeting time. For any whole-second starts and any two coprime whole-second periods, the lights will flash together. |
| 0:56 | Lean4Game. Prove it in your editor. `lean4game open number-theory` |

## Try the proof

After [setup](../../README.md#play-locally), run `lean4game open number-theory`.
In the game workspace, run `lean4game` in a terminal. New players start in
Divisibility Club. The film shows [Linear Congruences and CRT, level 9](../../games/number-theory/Game/Levels/LinCong/L09_crt_exists.lean).

The level asks for **a** solution, not necessarily the first. Since 5 and 7
are coprime, adding 35 seconds to a solution preserves both schedules. You can
always move a solution past both starting times.

<details>
<summary>Show the 16-line proof from the film</summary>

```lean
unfold IsGCD at h_coprime
obtain ⟨_, u, v, huv⟩ := h_coprime
use a * n * v + b * m * u
constructor
· unfold ModEq
  use b * u - a * u
  have h_eq : (a * n * v + b * m * u) - a = m * (b * u - a * u) + a * (m * u + n * v - 1)
  · ring
  rw [h_eq, huv]
  ring
· unfold ModEq
  use a * v - b * v
  have h_eq : (a * n * v + b * m * u) - b = n * (a * v - b * v) + b * (m * u + n * v - 1)
  · ring
  rw [h_eq, huv]
  ring
```

</details>

After solving the level, move the cursor between `rw [h_eq, huv]` and `ring`
in Zed. The terminal shows the goal before and after each tactic. You can also
use `[` and `]` to browse tactics in the terminal.

The [Number Theory Game](https://github.com/k88-b/NumberTheoryGame) is by
Konstantin Belyanin. Terminal views are typeset from a local run. The editor,
highlights and timing are animated. The film has original stereo music and
sound effects, with no narration.
