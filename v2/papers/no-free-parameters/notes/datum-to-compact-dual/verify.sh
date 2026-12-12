#!/bin/sh
# Requires the v2 project and its compiled Lean dependencies.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here/../../../.."
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/AnchorBound.*; rmdir "$tmp"' EXIT
lake env lean -DwarningAsError=true -R "$here" -o "$tmp/AnchorBound.olean" "$here/AnchorBound.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -DwarningAsError=true "$2"' sh "$tmp" "$here/Check.lean"
