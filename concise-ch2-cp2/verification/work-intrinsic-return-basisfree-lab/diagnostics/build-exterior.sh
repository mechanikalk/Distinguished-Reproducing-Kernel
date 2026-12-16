#!/bin/sh
set -eu
ulimit -s 65520
python3 -B diagnostics/exterior.py
for n in "$@"; do
  m=ReturnUnitExterior$n
  sh diagnostics/exterior-quick.sh -s 131072 -o "$m.olean" "$m.lean" >diagnostics/$n.log 2>&1 || { grep -v 'does not depend' diagnostics/$n.log|head -64; exit 1; }
  echo $m $(grep -c 'does not depend on any axioms' diagnostics/$n.log)
done
