#!/usr/bin/env python3
"""Run the eight registered selection checks and their axiom audit."""
from pathlib import Path
import json
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
targets = json.loads((root / "verification/targets.json").read_text())
raise SystemExit(subprocess.call(
    [sys.executable, str(root / "scripts/check_lean_axioms.py"),
     *targets, *sys.argv[1:]], cwd=root))
