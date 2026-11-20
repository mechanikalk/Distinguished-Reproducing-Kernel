#!/usr/bin/env python3
"""Build this package and freshly audit all of its imported declarations."""
from datetime import datetime, timezone
from pathlib import Path
import json
import hashlib
import os
import re
import subprocess
import sys

from verify_sources import ROOT, verify
from check_construction_imports import verify as verify_construction_imports
from check_proof_dependencies import verify as verify_proof_dependencies


def main():
    out = ROOT / "verification"
    out.mkdir(exist_ok=True)
    result = {"success": False, "full_paper_proved": False,
              "executed_at_utc": datetime.now(timezone.utc).isoformat()}
    try:
        before = verify()
        result.update(before)
        result["construction_import_audit"] = verify_construction_imports()
        lock = json.loads((ROOT / "lake-manifest.json").read_text())
        packages = {}
        for package in lock["packages"]:
            folder = ROOT / lock["packagesDir"] / package["name"]
            rev = subprocess.check_output(["git", "-C", str(folder), "rev-parse", "HEAD"], text=True).strip()
            if rev != package["rev"]:
                raise RuntimeError(f"Dependency revision mismatch: {package['name']}")
            packages[package["name"]] = rev
        result["dependency_revisions"] = packages
        env = os.environ.copy()
        for variable in ("LEAN_PATH", "LEAN_SRC_PATH"):
            env.pop(variable, None)
        for label, cmd in (
            ("dependency-guard-tests", [sys.executable, "scripts/test_proof_dependencies.py"]),
            ("build", ["lake", "build", "Particles"]),
            ("axioms", ["lake", "env", "lean", "-DwarningAsError=true", "checks/ParticleChecks.lean"]),
            ("premises", ["lake", "env", "lean", "-DwarningAsError=true", "checks/PremiseInventory.lean"]),
        ):
            run = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (out / f"{label}.log").write_text(run.stdout)
            if run.returncode:
                raise RuntimeError(f"{label} failed; inspect verification/{label}.log")
            if label == "axioms":
                matches = re.findall(r"PARTICLE_AUDIT total=(\d+) particle=(\d+) particleTheorems=(\d+)", run.stdout)
                if len(matches) != 1:
                    raise RuntimeError("Missing or duplicate declaration-audit result")
                total, particle, theorems = map(int, matches[0])
                result.update(audited_declarations=total,
                              particle_declarations=particle,
                              particle_theorem_declarations_including_generated=theorems)
            if label == "premises":
                matches = re.findall(
                    r"PARTICLE_PREMISES declarations=(\d+) withPropositions=(\d+) propositionBinders=(\d+) instanceBinders=(\d+)",
                    run.stdout)
                if len(matches) != 1:
                    raise RuntimeError("Missing or duplicate premise-inventory result")
                inventory_path = out / "premises.json"
                inventory = json.loads(inventory_path.read_text())
                keys = ("declaration_count", "declarations_with_proposition_binders",
                        "proposition_binder_count", "instance_binder_count")
                counts = dict(zip(keys, map(int, matches[0])))
                if any(inventory[key] != count for key, count in counts.items()):
                    raise RuntimeError("Premise inventory does not match this run")
                if counts["declaration_count"] != result["audited_declarations"]:
                    raise RuntimeError("Premise and axiom audits have different declaration coverage")
                result["premise_inventory"] = {
                    **counts, "path": "verification/premises.json",
                    "sha256": hashlib.sha256(inventory_path.read_bytes()).hexdigest()}
                endpoint_spec = json.loads((ROOT / "sources/premise-endpoints.json").read_text())
                declarations = {d["name"]: d for d in inventory["declarations"]}
                for name in endpoint_spec["endpoints"]:
                    declaration = declarations.get(name)
                    if declaration is None or declaration["kind"] != "theorem":
                        raise RuntimeError(f"Missing concrete certificate theorem: {name}")
                    proof_inputs = [p for p in declaration["parameters"] if p["is_proposition"]]
                    if proof_inputs:
                        raise RuntimeError(f"Extra proposition arguments in concrete certificate {name}: {proof_inputs}")
                result["concrete_certificate_audit"] = {
                    "endpoints": len(endpoint_spec["endpoints"]),
                    "extra_top_level_proposition_arguments": 0,
                    "scope": endpoint_spec["scope"]}
                result["proof_dependency_audit"] = verify_proof_dependencies(freshly_generated=True)
        if verify()["source_digest"] != before["source_digest"]:
            raise RuntimeError("Sources changed during verification")
        result["allowed_axioms"] = ["propext", "Classical.choice", "Quot.sound"]
        result["named_particle_theorems"] = sum(
            len(re.findall(r"(?m)^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected)\s+)?theorem\s", p.read_text()))
            for p in (ROOT / "Particles").glob("*.lean"))
        result["success"] = True
    except Exception as exc:
        result["error"] = str(exc)
    (out / "last-run.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    return 0 if result["success"] else 1


if __name__ == "__main__":
    sys.exit(main())
