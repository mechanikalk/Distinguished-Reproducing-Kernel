#!/usr/bin/env python3
"""Verify the reduced source manifest, paper checks, and local import closure."""
from pathlib import Path
import hashlib
import json
import re
from export_papers_lean import imported_modules

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / "source-manifest.json").read_text())
for name, expected in manifest["files"].items():
    path = root / name
    assert path.is_file(), f"Missing source: {name}"
    assert hashlib.sha256(path.read_bytes()).hexdigest() == expected["sha256"], name

claims = json.loads((root / "paper-claims.json").read_text())
check = root / claims["check_module"]
reports = re.findall(r"^#print axioms (\S+)$", check.read_text(), re.M)
assert reports == claims["root_declarations"], "Paper check roots differ from claim map"
assert len(reports) == len(set(reports)) == claims["root_declaration_count"]

seen = set()
pending = [root / "Drk.lean", check]
while pending:
    path = pending.pop()
    if path in seen:
        continue
    seen.add(path)
    for module in imported_modules(path.read_text()):
        local = root / (module.replace(".", "/") + ".lean")
        if local.is_file():
            pending.append(local)
        elif module == "Drk" or module.startswith(("Drk.", "checks.")):
            raise AssertionError(f"Missing local import {module} in {path}")
actual = set((root / "Drk").rglob("*.lean")) | set((root / "checks").glob("*.lean"))
actual.add(root / "Drk.lean")
assert seen == actual, f"Unreachable local files: {actual - seen}"
print(f"Verified {len(manifest['files'])} source files, {len(seen)} Lean files, "
      f"and {len(reports)} paper declaration checks.")
