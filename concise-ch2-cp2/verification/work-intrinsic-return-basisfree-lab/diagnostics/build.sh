#!/bin/sh
set -eu
ulimit -s 65520
i=0
for m in ReturnPureAction ReturnPureActionValue ReturnPureActionPartner ReturnPureActionForced
do
  i=$((i + 1))
  python3 -B diagnostics/make$i.py
  sh diagnostics/quick.sh -s 131072 -o "$m.olean" "$m.lean" >diagnostics/build$i.log 2>&1 || { head -48 diagnostics/build$i.log; exit 1; }
  echo $m: $(grep -c 'does not depend on any axioms' diagnostics/build$i.log)
done
sh diagnostics/quick.sh -s 131072 diagnostics/DepsAction.lean
