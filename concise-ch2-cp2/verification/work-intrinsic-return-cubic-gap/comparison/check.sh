#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
ulimit -s 65520
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
paths="$PWD:$(cat lean_path.txt)"
for p in ../../.lake/packages/*/.lake/build/lib/lean; do paths="$paths:$p"; done
LEAN_PATH="$paths" LEAN_SYSROOT="$L" exec "$L/bin/lean" -DwarningAsError=true -R "$PWD" comparison/CompareReal.lean
