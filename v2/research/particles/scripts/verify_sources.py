#!/usr/bin/env python3
"""Verify the frozen source set and all local imports without upstream access."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify():
    manifest = json.loads((ROOT / "sources/manifest.json").read_text())
    for rel, expected in manifest["files"].items():
        path = ROOT / rel
        if not path.is_file() or sha256(path) != expected:
            raise RuntimeError(f"Source hash mismatch: {rel}")
    actual_lean = {str(p.relative_to(ROOT)) for folder in
                   ("Particles", "Drk", "HilbertPolya", "checks")
                   for p in (ROOT / folder).rglob("*.lean")}
    actual_lean |= {"Particles.lean", "lakefile.lean"}
    expected_lean = {p for p in manifest["files"] if p.endswith(".lean")}
    if actual_lean != expected_lean:
        raise RuntimeError(f"Lean source set changed: {actual_lean ^ expected_lean}")
    provenance = json.loads((ROOT / "sources/provenance.json").read_text())
    actual_vendor = {str(p.relative_to(ROOT)) for folder in ("Drk", "HilbertPolya")
                     for p in (ROOT / folder).rglob("*.lean")}
    registered_vendor = {entry["path"] for entry in provenance["upstream"]["files"]}
    if actual_vendor != registered_vendor:
        raise RuntimeError(f"Vendored provenance coverage differs: {actual_vendor ^ registered_vendor}")
    baseline = json.loads((ROOT / "sources/drk-oct23-baseline.json").read_text())
    for entry in provenance["upstream"]["files"]:
        if sha256(ROOT / entry["path"]) != entry["sha256"]:
            raise RuntimeError(f"Vendored source changed: {entry['path']}")
        if entry["path"].startswith("Drk/") and (
                entry.get("origin") != "drk-oct23" or
                baseline["files"].get(entry["path"]) != entry["sha256"]):
            raise RuntimeError(f"DRK source differs from October 23 baseline: {entry['path']}")
    paper = provenance["paper"]
    if sha256(ROOT / paper["path"]) != paper["sha256"]:
        raise RuntimeError("Frozen PDF hash mismatch")
    local_edges = []
    external = set()
    for rel in sorted(actual_lean):
        content = (ROOT / rel).read_text()
        for line in re.findall(r"(?m)^import\s+([^\n]+)", content):
            for module in line.split():
                target = module.replace(".", "/") + ".lean"
                if target in actual_lean:
                    local_edges.append([rel, target])
                elif module.split(".")[0] in {"Mathlib", "Lean", "Init", "Std", "Lake"}:
                    external.add(module)
                else:
                    raise RuntimeError(f"Unresolved local import in {rel}: {module}")
    digest = hashlib.sha256(json.dumps(manifest["files"], sort_keys=True).encode()).hexdigest()
    return {"source_digest": digest, "hashed_files": len(manifest["files"]),
            "lean_files_including_config": len(actual_lean),
            "vendored_modules": len(provenance["upstream"]["files"]),
            "drk_baseline_date": baseline["snapshot_date"],
            "drk_baseline_modules": len(baseline["files"]),
            "vendored_drk_modules": sum(p.startswith("Drk/") for p in actual_vendor),
            "particle_modules": len(list((ROOT / "Particles").glob("*.lean"))),
            "local_import_edges": len(local_edges), "external_imports": sorted(external),
            "paper_sha256": paper["sha256"]}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
