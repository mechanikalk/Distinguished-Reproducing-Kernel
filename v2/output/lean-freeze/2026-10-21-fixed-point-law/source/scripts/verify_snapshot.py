#!/usr/bin/env python3
"""Verify every archived file against its source manifest (Python 3 only)."""
from pathlib import Path
import hashlib

root = Path(__file__).resolve().parents[1]
manifest = root / "SOURCE_SHA256SUMS"
count = 0
for line in manifest.read_text().splitlines():
    expected, name = line.split("  ", 1)
    path = root / name
    if not path.is_file():
        raise SystemExit(f"Missing snapshot file: {name}")
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"Snapshot hash mismatch: {name}")
    count += 1
print(f"Verified {count} files; snapshot ID sha256:{hashlib.sha256(manifest.read_bytes()).hexdigest()}")
