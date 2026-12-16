#!/bin/sh
# usage: lean.sh File.lean [-o out.olean]
D="$(cd "$(dirname "$0")" && pwd)"
L=/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct
unset LEAN_SRC_PATH
LEAN_PATH="$(cat "$D/lean_path.txt")" LEAN_SYSROOT=$L exec $L/bin/lean -DwarningAsError=true -R "$D" "$@"
