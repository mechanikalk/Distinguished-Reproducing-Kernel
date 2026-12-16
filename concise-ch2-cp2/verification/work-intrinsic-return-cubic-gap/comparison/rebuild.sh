#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
ulimit -s 65520
for suffix in Base Rational Tower Complex Agreement Image Transfer Fields Model Record; do
    module="ReturnCubicGap$suffix"
    sh lean.sh -o "$module.olean" "$module.lean"
done
sh comparison/check.sh
