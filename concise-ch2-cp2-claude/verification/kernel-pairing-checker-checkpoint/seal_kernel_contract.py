"""Bind a passed canonical audit and unchanged inputs to the exact private checker contract."""
from pathlib import Path
import argparse
import hashlib
import json
import os

D = Path(__file__).resolve().parent
K = D.parent
R = D.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
parser = argparse.ArgumentParser()
parser.add_argument("--audit-directory", required=True)
args = parser.parse_args()
A = (K / args.audit_directory).resolve()
assert A.is_relative_to(K) and A != K
terminal = read(A / "Audit-result.json")
assert terminal["returncode"] == 0
assert terminal["inputs_sha256"] == sha(A / "run-inputs.json")
assert terminal["candidate119_sources_and_bound_artifacts_unchanged"] is True
assert terminal["main112_sources_unchanged"] is True
assert terminal["full_main_axiom_audit_claimed"] is False
assert terminal["command"] == [
    "/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean",
    "-DwarningAsError=true", "-R", str(A), str(A / "Audit.lean")]
run_inputs = read(A / "run-inputs.json")
assert run_inputs["canonical_source_count"] == 119 and run_inputs["queried_owner_count"] == 91
bound_files = run_inputs["files"]
for relative, digest in bound_files.items():
    assert sha(R / relative) == digest, relative
for relative, digest in run_inputs["main112_source_files"].items():
    assert sha(R / relative) == digest, relative
prefix = "verification/work-kernel-pairing/canonical-candidate/"
sources = {path.removeprefix(prefix): digest for path, digest in bound_files.items()
           if path.startswith(prefix) and path.endswith(".lean")}
assert len(sources) == 119
baseline = read(D / "baseline/concise-audit.json")
old_sources = baseline["source_sha256"]
new_modules = {"Concise." + name for name in [
    "PairingRecovery", "PairingMember", "NoncompactPairing", "NoncompactPairingMember",
    "PhaseRecovery", "PhasePairingMember"]}
new_sources = {module.replace(".", "/") + ".lean" for module in new_modules}
new_sources.add("Concise/IncidenceValidityBase.lean")
assert sources.keys() - old_sources.keys() == new_sources
assert not old_sources.keys() - sources.keys()
assert {name for name, digest in old_sources.items() if sources[name] != digest} == {
    "Concise.lean", "Concise/ProjectiveArithmetic.lean", "Concise/CarriedArithmetic.lean",
    "Concise/IncidenceValidity.lean"}
owner_evidence = read(A / "owned-contract.json")
assert owner_evidence["owned_count"] == 69 and set(owner_evidence["modules"]) == new_modules
assert owner_evidence["all_91_fresh_axiom_sets_equal_prototype_or_preserved_baseline"] is True
assert owner_evidence["fresh91_axiom_report_sha256"] == sha(A / "owned-axioms.json")
assert owner_evidence["canonical_sources"] == {
    module.replace(".", "/") + ".lean": sources[module.replace(".", "/") + ".lean"]
    for module in new_modules}
owned = {}
for row in owner_evidence["rows"]:
    assert row["equal"] and row["builtin_axioms"] == row["memoized_axioms"]
    assert set(row["builtin_axioms"]) <= {"Classical.choice", "propext", "Quot.sound"}
    owned[row["name"]] = {"module": row["module"], "kind": row["kind"],
                          "axioms": sorted(row["builtin_axioms"])}
assert len(owned) == 69
route_evidence = read(A / "routes.json")
route_source = read(A / "route-specs.json")
assert route_evidence["status"] == "passed"
assert route_evidence["route_specs_sha256"] == sha(A / "route-specs.json")
assert route_evidence["local_graph_sha256"] == sha(A / "local-references-raw.json")
assert route_evidence["full_graph_sha256"] == sha(A / "full-imported-graph.json")
assert route_evidence["owned_axioms_sha256"] == sha(A / "owned-axioms.json")
history_evidence = read(A / "history-diagnostic-contract.json")
assert history_evidence["route_specs_sha256"] == sha(A / "route-specs.json")
assert history_evidence["routes_sha256"] == sha(A / "routes.json")
correspondence = read(A / "header-correspondence.json")
assert correspondence["status"] == "passed-comment-only-final-cohort-correspondence"
assert correspondence["new_audit_inputs_sha256"] == sha(A / "run-inputs.json")
assert correspondence["source_cohort_sha256"] == owner_evidence["canonical_source_cohort_sha256"]
for key in ["proof_text_unchanged", "fresh36_raw_preservation_passed",
            "fresh91_builtin_memo_audit_passed", "all_73_route_rows_unchanged_and_passed"]:
    assert correspondence[key] is True
route_results = {row["root"]: row for row in route_evidence["rows"]}
specs = {}
for row in route_source["rows"]:
    if row["module"] not in new_modules:
        continue
    root = row["root"]
    assert root in owned and route_results[root]["contract_passed"] is True
    assert set(row["external_forbidden"]) <= {"sorryAx"}
    actual = route_results[root]
    assert actual["full_forbidden_found"] == row["expected_full_diagnostic_found"]
    if not row["diagnostic_only"]:
        assert not actual["local_forbidden_found"]
    specs[root] = {key: row[key] for key in [
        "required", "direct_body", "forbidden", "forbidden_prefixes", "group", "diagnostic_only",
        "external_required"]}
    specs[root]["forbidden"] = sorted(set(row["forbidden"]) | set(row["external_forbidden"]))
    specs[root]["diagnostic_expected_present"] = actual["local_forbidden_found"]
assert len(specs) == 51 and sum(s["diagnostic_only"] for s in specs.values()) == 1
diagnostic = next((name, spec) for name, spec in specs.items() if spec["diagnostic_only"])
assert diagnostic[0] == "Concise.PairingMember.pairing_member_history"
assert diagnostic[1]["diagnostic_expected_present"] == [
    "Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis"]
assert {name for spec in specs.values() for name in spec["external_required"]} == {
    "ContinuousAt.eventually_ne"}
census = read(A / "census.json")
assert census["status"] == "passed"
actual_census = {"source_count": census["concise_modules"],
    **{key: census[key] for key in ["local_graph_rows", "owned_declarations", "owned_theorems", "namespace_theorems"]}}
assert actual_census == {"source_count": 119, "local_graph_rows": 10982,
    "owned_declarations": 4339, "owned_theorems": 3132, "namespace_theorems": 2925}
inputs = {os.path.relpath(R / path, K): digest for path, digest in bound_files.items()}
for filename in ["Audit-result.json", "run-inputs.json", "census.json", "local-references-raw.json",
                 "full-imported-graph.json", "owned-axioms.json", "owned-contract.json",
                 "expected-inventory.json", "route-specs.json", "routes.json", "history-diagnostic-contract.json",
                 "header-correspondence.json", "manifest.json"]:
    inputs[os.path.relpath(A / filename, K)] = sha(A / filename)
for filename in ["lower-status-manifest.json", "lower-checker-contract.json", "lower-checker-preflight.json"]:
    inputs["checker/" + filename] = sha(D / filename)
inputs["mapping/lower-checker-independent-review.json"] = sha(K / "mapping/lower-checker-independent-review.json")
scope = ("Current local TYPE/BODY route and exact69 module-owned AX gates. The pairing is recovered "
    "from a specified cubic kernel response within the retained complex scalar, carrier, chart, and "
    "sesquilinear structure. Arbitrary compatible forms are classified up to a cube-root scalar; "
    "anchor normalization derives a unique Hermitian representative. Projection uniqueness retains "
    "its nonnull pole, while quadrance/spread equalities are totalized ratios with geometric domains "
    "retained separately. Accepted-code/member results are semantic consequences of the existing "
    "coefficient proposition, not newly encoded geometric proposition membership. The compact-history "
    "diagnostic explicitly retains its independent-kernel geometric-context supplier. "
    "ContinuousAt.eventually_ne is checked in the separately frozen full imported audit, not this "
    "local graph. No global elimination of imported foundations or whole-history independence is claimed.")
contract = {"status": "sealed-canonical-contract", "main_applied": False,
    "audit_directory": str(A.relative_to(K)), "inputs_sha256": inputs,
    "lower_checker_sha256": sha(D / "check_concise.lower-staged.py"),
    "template_sha256": sha(D / "kernel-audit-template.pyfrag"),
    "sources_sha256": sources, "new_owned_contract": owned, "route_specs": specs,
    "census": actual_census, "scope": scope,
    "frozen_full_imported_route_evidence": {
        "path": str((A / "routes.json").relative_to(R)), "sha256": sha(A / "routes.json"),
        "scope": "Frozen full imported graph evidence, distinct from current local-route checks."}}
(D / "kernel-final-contract.json").write_text(json.dumps(contract, indent=2) + "\n")
print(json.dumps({"status": contract["status"], "sha256": sha(D / "kernel-final-contract.json"),
                  "sources": len(sources), "owners": len(owned), "routes": len(specs),
                  "full_main_axiom_audit_claimed": False}, indent=2))
