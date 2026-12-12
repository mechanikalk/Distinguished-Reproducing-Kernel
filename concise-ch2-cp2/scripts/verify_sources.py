#!/usr/bin/env python3
"""Verify the frozen intake without requiring access to the old workspace."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
manifest = json.loads((ROOT / "docs/source-manifest.json").read_text())
errors = []
for entry in manifest["files"]:
    path = ROOT / entry["path"]
    if not path.is_file():
        errors.append(f"Missing: {entry['path']}")
        continue
    if hashlib.sha256(path.read_bytes()).hexdigest() != entry["sha256"]:
        errors.append(f"Changed since intake: {entry['path']}")

for name, path in [
    ("fpl", "papers/no-free-parameters/pdf/no-free-parameters-hybrid.pdf"),
    ("thermodynamics", "papers/thermodynamics/pdf/thermodynamics.pdf"),
    ("logicality", "papers/logicality/pdf/logicality.pdf"),
]:
    record = json.loads((ROOT / f"docs/provenance/{name}-zenodo-latest.json").read_text())
    recorded = record["files"][0]["checksum"]
    pdf = ROOT / path
    if not pdf.is_file() or "md5:" + hashlib.md5(pdf.read_bytes()).hexdigest() != recorded:
        errors.append(f"Publication checksum mismatch: {path}")

if errors:
    raise SystemExit("\n".join(errors))
print(f"Verified {len(manifest['files'])} imported files and all three publication checksums.")
