#!/bin/sh
set -eu
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
ulimit -s 65520
paths="$PWD:$PWD/../../.lake/build/lib/lean:$L/lib/lean"
for p in "$PWD"/../../.lake/packages/*/.lake/build/lib/lean; do paths="$paths:$p"; done
LEAN_PATH="$paths" LEAN_SYSROOT="$L" exec "$L/bin/lean" -s 131072 -R "$PWD" "$@"
