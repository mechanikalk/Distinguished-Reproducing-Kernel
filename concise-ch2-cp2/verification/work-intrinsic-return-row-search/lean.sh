#!/bin/sh
set -eu
cd "$(dirname "$0")"
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
LEAN_PATH="$PWD:$(cat lean_path.txt)" LEAN_SYSROOT="$L" exec python3 -B "$PWD/lean_guard.py" "$L/bin/lean" -DwarningAsError=true -R "$PWD" "$@"
