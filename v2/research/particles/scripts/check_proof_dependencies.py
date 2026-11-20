#!/usr/bin/env python3
"""Guard reviewed claim dependencies using compiled expressions, not imports.

This is a regression boundary, not an automatic proof of physical relevance or
of premise discharge. Lean checks applications; the ledger reviews their
objects and domains. Source hashes pin that review, including definition bodies
and proof-bearing types which a top-level binder check would miss.
"""
from collections import deque
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
EDGES = ("type_references", "body_references")


def closure(declarations, roots):
    reached = set()
    queue = deque(roots)
    while queue:
        name = queue.popleft()
        if name in reached:
            continue
        if name not in declarations:
            raise RuntimeError(f"Missing compiled local declaration: {name}")
        reached.add(name)
        for edge in EDGES:
            queue.extend(declarations[name][edge])
    return reached


def prefixed(name, prefixes):
    return any(name == p or name.startswith(p + ".") for p in prefixes)


def audit(inventory, policy, read_source, certificate_endpoints):
    if set(certificate_endpoints) != set(policy["claim_roots"].get("concrete_certificates", [])):
        raise RuntimeError("Concrete certificate and dependency-policy lists differ")
    declarations = {d["name"]: d for d in inventory["declarations"]}
    if len(declarations) != len(inventory["declarations"]):
        raise RuntimeError("Duplicate compiled declaration")
    claims = {}
    all_reached = set()
    for label, roots in policy["claim_roots"].items():
        if not roots:
            raise RuntimeError(f"Empty claim bundle: {label}")
        reached = closure(declarations, roots)
        all_reached.update(reached)
        for name in sorted(reached):
            module = declarations[name]["module"]
            if module in policy["forbidden_modules"] or prefixed(
                    name, policy["forbidden_declarations"]):
                raise RuntimeError(f"Unbridged audit dependency in {label}: {name}")
            allowed = policy["restricted_modules"].get(module)
            if allowed is not None and not prefixed(name, allowed):
                raise RuntimeError(f"Unreviewed dependency in {label}: {name}")
        claims[label] = {"roots": roots, "local_declarations": len(reached),
                         "local_modules": len({declarations[n]["module"] for n in reached}),
                         "conditional_helpers": sorted(n for n in reached
                             if any(p["is_proposition"] for p in declarations[n]["parameters"]))}

    # Check callers in the complete inventory, including same-module calls.
    # This intentionally notices a new use even outside the claim-root closure.
    for helper, expected in policy["reviewed_callers"].items():
        if helper not in declarations:
            raise RuntimeError(f"Missing reviewed helper: {helper}")
        actual = sorted(d["name"] for d in declarations.values()
                        if helper in set(d["type_references"] + d["body_references"]))
        if actual != sorted(expected):
            raise RuntimeError(f"Caller set changed; review discharge for {helper}: {actual}")

    source_paths = {declarations[n]["module"].replace(".", "/") + ".lean"
                    for n in all_reached}
    if source_paths != set(policy["reviewed_sources"]):
        difference = source_paths ^ set(policy["reviewed_sources"])
        raise RuntimeError(f"Claim source closure changed; review required: {sorted(difference)}")
    for path, expected in policy["reviewed_sources"].items():
        if hashlib.sha256(read_source(path)).hexdigest() != expected:
            raise RuntimeError(f"Claim source changed; review domains and discharges: {path}")

    return {"scope": policy["scope"], "claim_bundles": claims,
            "root_count": len({n for roots in policy["claim_roots"].values() for n in roots}),
            "local_declarations": len(all_reached), "reviewed_source_modules": len(source_paths),
            "reviewed_helper_caller_sets": len(policy["reviewed_callers"]),
            "unbridged_audit_dependencies": 0,
            "limitations": "Local expression references do not encode application arguments or prove physical correspondence. Lean checks proof terms; the human-reviewed domain and discharge ledgers identify their scope. External dependencies are covered by the separate transitive axiom audit."}


def require_verified_snapshot(report, source_digest, inventory_sha256):
    if (not report.get("success") or report.get("source_digest") != source_digest or
            report.get("premise_inventory", {}).get("sha256") != inventory_sha256):
        raise RuntimeError("Stale or unverified premise inventory; run scripts/check.py")


def verify(*, freshly_generated=False):
    """Only check.py may assert freshness immediately after regenerating Lean inventory.

    Standalone use requires the successful current-source verification record;
    it cannot mistake an earlier inventory for evidence about new callers.
    """
    inventory_bytes = (ROOT / "verification/premises.json").read_bytes()
    if not freshly_generated:
        from verify_sources import verify as verify_sources
        current = verify_sources()
        report = json.loads((ROOT / "verification/last-run.json").read_text())
        require_verified_snapshot(report, current["source_digest"],
                                  hashlib.sha256(inventory_bytes).hexdigest())
    inventory = json.loads(inventory_bytes)
    policy = json.loads((ROOT / "sources/proof-dependency-policy.json").read_text())
    certificates = json.loads((ROOT / "sources/premise-endpoints.json").read_text())["endpoints"]
    result = audit(inventory, policy, lambda p: (ROOT / p).read_bytes(), certificates)
    output = ROOT / "verification/proof-dependencies.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    return {"path": str(output.relative_to(ROOT)),
            "sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
            **{k: v for k, v in result.items() if k != "claim_bundles"}}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
