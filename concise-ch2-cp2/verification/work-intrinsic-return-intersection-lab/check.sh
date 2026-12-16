#!/bin/sh
set -eu
cd "$(dirname "$0")"
ulimit -s 65520
mkdir -p diagnostics
for part in Axis Output Basis Motion Read Spine Datum Solution Original
do
    module="ReturnIntersection$part"
    log="diagnostics/$module.log"
    sh lean.sh -s 131072 -o "$module.olean" "$module.lean" >"$log" 2>&1 || { cat "$log"; exit 1; }
    expected=$(grep -c '^#print axioms ' "$module.lean")
    seen=$(grep -c 'does not depend on any axioms' "$log")
    [ "$seen" = "$expected" ] || { cat "$log"; exit 1; }
    printf '%s  %s checks passed\n' "$module" "$seen"
done
sh lean.sh -s 131072 diagnostics/Dependencies.lean >diagnostics/deps.log 2>&1 || { cat diagnostics/deps.log; exit 1; }
cat diagnostics/deps.log
