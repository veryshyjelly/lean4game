# Running a game locally

Use the [Docker development setup](../development.md#docker-development) to
try TestGame. For a different game, prepare a trusted Linux build with its
exact toolchain and dependencies as described in [server setup](../server/setup.md#installing-prebuilt-games).
Use a separate Compose project and a prepared games volume, not a writable
checkout. Start the API, then use the [installed CLI](../../cli/README.md#install):

```sh
lean4game ls --server http://localhost:8000
lean4game open SHORTNAME --server http://localhost:8000
```

The server reads prebuilt data; rebuild outside the running deployment after
editing game sources. Reopen the same game with `--server URL` to switch
servers while keeping your proof folder and progress.
