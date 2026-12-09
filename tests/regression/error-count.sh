#!/usr/bin/env bash
# RED/GREEN regression test: a translation reports each error once.
#
# The gap inventory counts the `[Error]` lines Aeneas prints, so an error reported twice for one
# cause reads as a regression. The case directory holds `expected-errors`: the number of `[Error]`
# lines the translation must print, with the reason for each in the case's comments.
#
# Usage: error-count.sh <crate-dir-name>
set -uo pipefail
cd "$(dirname "$0")" || exit 2

crate=$(realpath "${1:?usage: error-count.sh <crate-dir-name>}")
mod=$(basename "$crate" | tr '-' '_')
expected=$(cat "$crate/expected-errors") || { echo "FAIL: $crate has no expected-errors"; exit 2; }

AENEAS=${AENEAS:-$HOME/src/aeneas/src/_build/default/main.exe}
CHARON=${CHARON:-$HOME/src/aeneas/charon/bin/charon}
CHARON_TARGET=${CHARON_TARGET_DIR:-$HOME/.cache/charon-target}
mkdir -p "$CHARON_TARGET"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$crate/." "$work/"
cd "$work" || exit 2

CHARON_TARGET_DIR="$CHARON_TARGET" "$CHARON" cargo --preset=aeneas \
  --start-from "$mod::*" -- --lib > charon.log 2>&1
llbc=$(ls ./*.llbc 2>/dev/null | head -1)
[ -n "$llbc" ] || { echo "FAIL: charon produced no .llbc"; grep -E "^error" -A2 charon.log | head -6; exit 1; }

"$AENEAS" -backend lean -dest "$work/out" "$llbc" > aeneas.log 2>&1
actual=$(sed 's/\x1b\[[0-9;]*m//g' aeneas.log | grep -c '^\[Error\]')
if [ "$actual" -ne "$expected" ]; then
  echo "FAIL: $actual errors reported, expected $expected ($crate)"
  sed 's/\x1b\[[0-9;]*m//g' aeneas.log | grep '^\[Error\]'
  exit 1
fi
echo "PASS: $actual errors reported, as expected ($crate)"
