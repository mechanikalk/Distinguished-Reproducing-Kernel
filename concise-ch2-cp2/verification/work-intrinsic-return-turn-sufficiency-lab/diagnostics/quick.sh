#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
LEAN_PATH="$PWD:$PWD/../work-intrinsic-return-row-datum:$PWD/../work-intrinsic-return-one-phase:$PWD/../work-intrinsic-return-local-squares:$PWD/../work-intrinsic-return-unit-forms:$PWD/../work-intrinsic-return-closure:$PWD/diagnostics/cache:$(cat lean_path.txt)" LEAN_SYSROOT="$L" exec "$L/bin/lean" -DwarningAsError=true -R "$PWD" "$@"
