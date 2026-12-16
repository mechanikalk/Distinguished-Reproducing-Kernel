#!/bin/sh
set -eu
ulimit -s 65520
python3 -B diagnostics/mirror.py
sh diagnostics/exterior-quick.sh -s 131072 -o ReturnUnitMirror.olean ReturnUnitMirror.lean >diagnostics/Mirror.log 2>&1 || { head -44 diagnostics/Mirror.log; exit 1; }
cat diagnostics/Mirror.log
sh diagnostics/exterior-quick.sh -s 131072 diagnostics/DepsMirror.lean
