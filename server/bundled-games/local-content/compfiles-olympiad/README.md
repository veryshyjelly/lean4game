# Compfiles Olympiad

The pilot has two warm-ups and two Compfiles challenges. Play at
<http://localhost:8000/g/local-content/compfiles-olympiad> after starting
`docker compose up --build` from the repository root. See [Credits](CREDITS.md)
for the source pin, adaptations, and licenses.

## Author and verify in Docker

Edit `Game/Levels/` in the checkout and register new challenges in
`coverage.json`. Keep existing world and level identifiers stable. Add a
pinned source link and adaptation details to `CREDITS.md`. The game's Lake
lockfile and toolchain are pinned. `docker compose up --build --watch` rebuilds
the image on edits; `MakeGame` metadata and Lake packages stay inside Docker.

```sh
# Pilot proofs, hints, progression and theorem inventory (container-local)
docker compose run --rm --build compfiles-smoke

# Pinned upstream source and extractor vs. manifest and built level metadata
docker compose run --rm --build compfiles-audit

# Strict audit: fail while any upstream problem remains unmapped
docker compose run --rm compfiles-audit --strict
```

Report mode permits missing IDs only; unknown or duplicate IDs, reused or
missing level addresses, and untracked challenges fail in either mode. The
extractor is an audit input, not a generator for the game. The two pilot
warm-ups are deliberately excluded from coverage. Add a `formulations.json`
record only after reviewing the individual pinned declaration. Use `ordinary`
for a directly playable proof goal or `custom` with a reason when the goal
needs reformulation. IDs without a review record are reported as unreviewed.

`Puzzle` records the goal and hints from a checked reference proof without
leaving the reference theorem in the player's environment. Each warm-up lemma
is declared and added to the next level's inventory, where players can use it.
See the [Docker development guide](../../../../doc/development.md#docker-development)
for offline production-image checks and volume behavior.
