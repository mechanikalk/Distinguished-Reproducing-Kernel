#!/bin/sh
set -eu
ulimit -s 65520
python3 -B diagnostics/carry.py
sh diagnostics/quick.sh -s 131072 -o ReturnPureCarry.olean ReturnPureCarry.lean >diagnostics/buildCarry.log 2>&1 || { head -56 diagnostics/buildCarry.log; exit 1; }
cat diagnostics/buildCarry.log
sh diagnostics/quick.sh -s 131072 diagnostics/DepsCarry.lean
