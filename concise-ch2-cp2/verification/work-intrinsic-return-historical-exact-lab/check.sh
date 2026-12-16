#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B audit.py --names
sh lean.sh Fast.lean
python3 -B audit.py --select
sh lean.sh -o HistoricalEqualityBoundary.olean HistoricalEqualityBoundary.lean
sh lean.sh Targets.lean
python3 -B audit.py
