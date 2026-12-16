#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
LEAN_PATH="$PWD:/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic:/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-intrinsic-return-row-datum:$PWD/diagnostics/cache" LEAN_SYSROOT="$L" exec "$L/bin/lean" -DwarningAsError=true -R "$PWD" "$@"
