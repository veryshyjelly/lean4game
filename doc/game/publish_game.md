# Publishing games

This distribution plays prebuilt games. It does not accept GitHub imports or
build uploaded source at runtime. Provide the operator with a reproducible game
build and its pinned toolchain and dependencies. See [installing prebuilt games](../server/setup.md#installing-prebuilt-games).

After installation, run `lean4game open SHORTNAME` and verify a level. The operator
controls which games are featured. To publish an update, prepare the replacement
build outside the live installation and deploy it under the same game ID.
