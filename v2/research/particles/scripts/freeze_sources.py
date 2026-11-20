#!/usr/bin/env python3
"""Intentionally refresh local hashes after reviewed edits; never called by checks."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    provenance = json.loads((ROOT / "sources/provenance.json").read_text())
    for entry in provenance["upstream"]["files"]:
        if digest(ROOT / entry["path"]) != entry["sha256"]:
            raise RuntimeError(f"Upstream source changed: {entry['path']}")
    paper = provenance["paper"]
    if digest(ROOT / paper["path"]) != paper["sha256"]:
        raise RuntimeError("Frozen PDF changed")
    paths = [ROOT / name for name in
             ("README.md", ".gitignore", "Particles.lean", "lean-toolchain",
              "lakefile.lean", "lake-manifest.json")]
    for folder in ("Drk", "HilbertPolya", "Particles", "checks", "docs", "scripts", "sources"):
        paths.extend(p for p in (ROOT / folder).rglob("*")
                     if p.is_file() and "__pycache__" not in p.parts
                     and p.name != "manifest.json")
    files = {str(p.relative_to(ROOT)): digest(p) for p in sorted(paths)}
    (ROOT / "sources/manifest.json").write_text(json.dumps({"schema_version": 1,
        "description": "Reviewed source set; verification outputs and caches are excluded.",
        "files": files}, indent=2) + "\n")
    print(f"Frozen {len(files)} files; upstream provenance preserved")


if __name__ == "__main__":
    main()
