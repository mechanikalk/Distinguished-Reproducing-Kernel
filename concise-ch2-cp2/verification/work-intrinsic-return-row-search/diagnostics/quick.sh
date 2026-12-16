#!/bin/sh
set -eu
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
LEAN_PATH="$PWD:$L/lib/lean:/Users/socrates/projects/physics/fpl/concise-ch2-cp2/.lake/build/lib/lean:$PWD/diagnostics/objects:$(cat lean_path.txt)" LEAN_SYSROOT="$L" exec python3 -B "$PWD/lean_guard.py" "$L/bin/lean" -s 131072 -DwarningAsError=true -R "$PWD" "$@"
