#!/bin/sh
set -eu
cd "$(dirname "$0")"
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
LEAN_PATH="$PWD:$(cat lean_path.txt)" LEAN_SYSROOT="$L" exec "$L/bin/lean" -DwarningAsError=true -R "$PWD" "$@"
