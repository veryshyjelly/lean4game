# Setup

For a single laptop, follow the [Docker Hub quick start](../../README.md#play-locally).
It includes the native CLI and Zed extension. The API has no built-in login;
keep it on loopback. For shared machines, require authentication at the proxy.

Run the [Docker API image](../../README.md#hosting-with-docker) on a Linux host
with unprivileged user namespaces and a suitable AppArmor and seccomp profile.
Keep Bubblewrap enabled. Bind the API to loopback behind a TLS proxy such as
[nginx](../../deploy/nginx/leangame.conf). Configure `server_name` and TLS
certificates, and avoid logging instance URLs or proof text. Keep port 9091
private if metrics are enabled. Test proof checks as well as game discovery:
a successful catalog response does not verify that the sandbox works.

## Manage a local server

If you installed with the [Docker quick start](../../README.md#play-locally),
`docker stop lean4game` pauses the local server and `docker start lean4game`
starts it again without reinstalling. Run `lean4game open` and press Enter to resume.

`lean4game upgrade` updates the client only. To replace the local server, save
and close your editor and dock. If `lean4game` is the container the quick start
created, run `docker stop lean4game && docker rm lean4game`, then rerun the
quick start. It reuses a matching container but won't replace an older or
manually created one. See [Zed installation](../../zed/README.md#install-from-source)
if you also need a new extension.

Keep the host proof library (`~/Lean4GameProofs` by default) and trust records
(`~/.lean4game`). Replacing the container does not remove either.

## Installing prebuilt games

Games are prepared outside the running server. Use a trusted Linux build for the
runtime architecture, toolchain and GameServer version. Supply the complete game
under `GAMES_DIR/<shortname>/` (lowercase), including Lean sources, the pinned
`lean-toolchain`, Lake dependencies, compiled modules, `.lake/gamedata/game.json`,
level data and translations. A metadata-only export is not playable. Use the
bundled ARM64 or x86-64 catalog or mount an already populated named volume read-only at
`/app/games`. Do not mount your development checkout.

Set `listImportedGames` to list all installed games or use `featuredGames` to
select them. Bundled IDs take precedence. Verify `/api/games`, run
`lean4game open SHORTNAME --server https://your-server` and check a level after deployment. For read-only images set
`LEAN4GAME_OFFLINE_TOOLCHAIN=true` and include each exact release ahead of time.

## Deploying an update

Build and test a replacement image separately. Drain active proof sessions
before replacing the container. Keep the prior image, configuration and
volumes for rollback. Use a new prebuilt catalog for changes to game sources.
