#!/bin/bash
set -eu
cd "$(dirname "$0")"
here=$PWD
root=$(cd ../../.. && pwd)
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1 LEAN_SYSROOT="$L"
ulimit -s 65520
work=$(mktemp -d)
trap 'rm -f "$work"/{names.txt,selected.txt,quick.tsv,fast-graph.tsv,selected.tsv,selected-graph.tsv,HistoricalEqualityBoundary.lean,HistoricalEqualityBoundary.olean,Fast.lean,Targets.lean}; rmdir "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$root/.lake/build/lib/lean:$L/lib/lean"
for p in "$root"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
cp "$here/../prior/HistoricalEqualityBoundary.lean" .
cp "$here/fast.txt" Fast.lean
cp "$here/targets.txt" Targets.lean
python3 -B "$here/inspect_types.py" --live --names
"$L/bin/lean" -s 131072 Fast.lean
python3 -B "$here/inspect_types.py" --live --select
"$L/bin/lean" -s 131072 -o HistoricalEqualityBoundary.olean HistoricalEqualityBoundary.lean
"$L/bin/lean" -s 131072 Targets.lean
python3 -B "$here/inspect_types.py" --live
