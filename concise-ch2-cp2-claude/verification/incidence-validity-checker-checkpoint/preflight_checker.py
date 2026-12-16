"""Preflight private checker gates on the fresh private candidate graph and AX queries.

This does not build or write the main checkout.  A complete main audit remains required.
"""
from pathlib import Path
import argparse
import copy
import hashlib
import importlib.util
import json

D = Path(__file__).resolve().parent
Q = D.parent
parser = argparse.ArgumentParser()
parser.add_argument("--final", action="store_true",
                    help="Require the successful final strict private audit and pinned inputs.")
args = parser.parse_args()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
checker = D / "check_concise.py"
spec = importlib.util.spec_from_file_location("private_validity_checker", checker)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
graph_path = Q / "concise-audit/local-references-raw.json"
axioms_path = Q / "concise-audit/owned-axioms.json"
graph_before, axioms_before = sha(graph_path), sha(axioms_path)
strict_evidence = None
if args.final:
    audit_directory = Q / "concise-audit"
    audit_result_path = audit_directory / "Audit-result.json"
    run_inputs_path = audit_directory / "run-inputs.json"
    route_path = audit_directory / "routes.json"
    audit_result, run_inputs, full_routes = map(read, (audit_result_path, run_inputs_path, route_path))
    assert audit_result["returncode"] == 0
    assert "-DwarningAsError=true" in audit_result["command"]
    assert audit_result["inputs_sha256"] == sha(run_inputs_path)
    assert audit_result["audit_source_sha256"] == run_inputs["audit_source_sha256"] == sha(audit_directory / "Audit.lean")
    assert all(audit_result[key] for key in ("candidate_sources_and_artifacts_unchanged",
                                          "baseline111_sources_unchanged", "private_umbrella_unchanged"))
    assert full_routes["status"] == "passed"
    assert (full_routes["route_count"], full_routes["enforced_route_count"],
            full_routes["diagnostic_route_count"]) == (73, 66, 7)
    assert all(row["all_listed_suppliers_absent"] for row in full_routes["rows"]
               if not row["diagnostic_only"])
    strict_evidence = {"result_sha256": sha(audit_result_path), "inputs_sha256": sha(run_inputs_path),
                       "audit_source_sha256": sha(audit_directory / "Audit.lean"),
                       "full_imported_routes_sha256": sha(route_path),
                       "enforced_full_imported_routes": 66, "diagnostic_full_imported_routes": 7}
rows = read(graph_path)
fresh = read(axioms_path)
inputs = read(D / "checker-inputs-candidate.json")
assert fresh["status"] == "passed" and fresh["owned_count"] == 269
assert len(fresh["rows"]) == 269
fresh_by_name = {row["name"]: row for row in fresh["rows"]}
assert len(fresh_by_name) == 269
by_name = {row["name"]: row for row in rows}
assert len(by_name) == len(rows) == 10913
assert sum(row["module"] == "Concise" or row["module"].startswith("Concise.")
           for row in rows) == 4270
for name, audited in fresh_by_name.items():
    row = by_name[name]
    assert audited["module"] == row["module"] and audited["kind"] == row["kind"]
    assert audited["equal"] and sorted(audited["builtin_axioms"]) == sorted(audited["memoized_axioms"])
    # The full imported AX export and local graph must describe the same source terms.
    for key in ("type_references", "body_references"):
        assert sorted(n for n in audited[key] if n in by_name) == sorted(row[key]), (name, key)
    row["axioms"] = sorted(audited["builtin_axioms"])
    row["axioms_audited"] = True
for row in rows:
    if row["name"] not in fresh_by_name:
        row["axioms"] = []
        row["axioms_audited"] = False
# No previously recorded AX result is relabelled as a fresh query.
assert set(inputs["specs"]) <= fresh_by_name.keys()
certificate = module.certificate_route_audit(rows)
construction = module.geometric_construction_audit(rows)
new_audit = module.incidence_validity_audit(rows, construction, inputs["source_paths"])
assert len(certificate) == 122 and len(construction["routes"]) == 245
assert len(new_audit["routes"]) == 39
assert all(row["old_validity_suppliers_reached"] == sorted(
    "Concise.ProjectiveArithmetic." + op + "_valid" for op in ("add", "neg", "sub", "mul"))
    for row in new_audit["unchanged_power_data_wrapper_diagnostics"].values())

negative = []
def rejects(label, mutate, expected_fragment):
    altered_rows = copy.deepcopy(rows)
    altered_construction = copy.deepcopy(construction)
    altered_sources = list(inputs["source_paths"])
    mutate(altered_rows, altered_construction, altered_sources)
    try:
        module.incidence_validity_audit(altered_rows, altered_construction, altered_sources)
    except module.AuditError as error:
        assert expected_fragment in str(error), (label, str(error))
        negative.append({"case": label, "rejected": True, "error": str(error)})
    else:
        raise AssertionError("False evidence accepted: " + label)

new_owner = "Concise.IncidenceValidity.valid_of_nonzero"
def find(rs, name):
    return next(row for row in rs if row["name"] == name)

rejects("missing-new-owner", lambda rs, cs, ss: rs.remove(find(rs, new_owner)), "exact16-owner")
rejects("unexpected-new-owner-axiom", lambda rs, cs, ss:
        find(rs, new_owner)["axioms"].append("sorryAx"), "kind/axiom contract")
rejects("new-owner-kind-changed", lambda rs, cs, ss:
        find(rs, new_owner).__setitem__("kind", "definition"), "kind/axiom contract")
rejects("new-owner-not-freshly-audited", lambda rs, cs, ss:
        find(rs, new_owner).__setitem__("axioms_audited", False), "kind/axiom contract")
rejects("new-source-omitted", lambda rs, cs, ss:
        ss.remove("Concise/IncidenceValidity.lean"), "source cohort")
rejects("prototype-imported", lambda rs, cs, ss:
        rs.append({"name": "Concise.ConstructionValidityCore.synthetic",
                   "module": "Concise.ConstructionValidityCore"}), "prototype imported")
rejects("old-validity-added-to-bridge", lambda rs, cs, ss:
        find(rs, new_owner)["body_references"].append("Concise.ProjectiveArithmetic.add_valid"),
        "Old validity proof or fixed certificate")
rejects("fixed-certificate-added-to-bridge", lambda rs, cs, ss:
        find(rs, new_owner)["body_references"].append("Concise.IncidenceCertificateCore.additionCertificate"),
        "Old validity proof or fixed certificate")
actual_root = "Concise.FieldIncidenceSolution.carried_reciprocal_of_formula"
rejects("actual-body-bridge-call-removed", lambda rs, cs, ss:
        find(rs, actual_root)["body_references"].remove("Concise.IncidenceValidity.reciprocal_of_formula"),
        "Wrong incidence-validity route")
rejects("geometry-reconciliation-omitted", lambda rs, cs, ss:
        cs["routes"].pop("Concise.IncidenceValidity.addition_of_formula"), "not independently reconciled")
rejects("finite-division-routed-through-classical-iff", lambda rs, cs, ss:
        find(rs, "Concise.IncidenceValidity.division_of_formula")["body_references"].append(
            "Concise.IncidenceValidity.division_valid_iff_of_formula"),
        "not independently reconciled")
assert graph_before == sha(graph_path) and axioms_before == sha(axioms_path)
result = {
    "status": ("passed-private-candidate-preflight-after-final-strict-audit" if args.final else
               "passed-private-candidate-preflight-final-strict-audit-pending"),
    "scope": "Only the269 declarations queried afresh are marked AX-audited; all39 new gate roots belong to that set. Full main build/audit remains a separate required step.",
    "final_strict_private_audit": strict_evidence,
    "checker_sha256": sha(checker), "checker_inputs_sha256": sha(D / "checker-inputs-candidate.json"),
    "local_graph_sha256": graph_before, "fresh269_axioms_sha256": axioms_before,
    "graph_rows": len(rows), "candidate_owned": 4270, "fresh_owned_axiom_rows": 269,
    "certificate_routes_passed": len(certificate),
    "geometric_routes_passed": len(construction["routes"]),
    "incidence_validity_audit": new_audit,
    "negative_tests": negative,
    "no_main_files_written": True,
}
(D / "candidate-preflight.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: v for k, v in result.items() if k not in
                  {"incidence_validity_audit", "negative_tests"}}, indent=2))
print("False-evidence cases rejected:", len(negative))
