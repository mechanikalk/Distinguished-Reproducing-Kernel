#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
LEAN_PATH="$PWD:$PWD/../work-intrinsic-return-weaker-step-lab:$PWD/../work-intrinsic-return-unit-forms:$PWD/diagnostics/cache:$(cat lean_path.txt)" LEAN_SYSROOT="$L" exec "$L/bin/lean" -DwarningAsError=true -R "$PWD" "$@"
