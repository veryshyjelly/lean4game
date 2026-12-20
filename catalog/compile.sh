#!/bin/sh
# One isolated stage per game. Preflight writes the package allowlists.
set -eu
cd /app/server/bundled-games
set -- */
[ "$#" = 1 ] && [ -s "../bindings/${1%/}" ] || exit 1
cd "$1"
mkdir .lake
ln -s /judge/.lake/packages .lake/packages
lake -q build
test -s .lake/gamedata/game.json
rm .lake/packages
mkdir .lake/packages
while read -r package; do mkdir ".lake/packages/$package"; done < "../../bindings/${1%/}"
