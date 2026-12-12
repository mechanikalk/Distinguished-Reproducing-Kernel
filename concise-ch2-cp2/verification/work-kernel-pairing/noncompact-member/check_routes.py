"""Check full imported TYPE/BODY routes without pruning geometric or scalar foundations."""
from collections import deque
from pathlib import Path
import hashlib
import json

D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
raw = read(D / "full-graph.json")
graph = {row["name"]: row for row in raw}
assert len(graph) == len(raw) and not any(row["kind"] == "missing" for row in raw)
axes = read(D / "owned-axioms.json")
assert axes["status"] == "passed" and axes["owned_count"] == len(axes["rows"]) == 5
assert all(row["equal"] and row["builtin_axioms"] == row["memoized_axioms"] for row in axes["rows"])
assert read(D / "audit-2-result.json")["returncode"] == 0
forbidden = [
    "Concise.CubicCertificate.certificate", "Concise.CubicCertificate.certificateCode",
    "Concise.CubicCertificate.certificate_infers", "Concise.CubicCertificate.certificate_accepted",
    "Concise.CubicCertificate.certificateCode_accepted", "Concise.CubicCertificate.solution_member",
    "Concise.CubicCertificate.coefficientCertificates", "Concise.CubicCertificate.coefficientCalculations_checked",
    "Concise.CompactCubicCore.multiplication_normalizes", "Concise.CompactCubicCore.coefficient_complete",
    "Concise.PolynomialSemanticsCore.cubic_certificate", "Concise.KernelFromCore.cube_as_table",
    "Concise.KernelFromCore.compact_kernel", "Concise.KernelFromCore.noncompact_kernel",
    "Concise.CubicBridge.actual_kernel_expansion",
    "Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis", "sorryAx",
]
direction_forbidden = ["Concise.QuadranceSpread.projected", "Concise.QuadranceSpread.quadrance",
                       "Concise.QuadranceSpread.pointLineSpread", "Concise.GenericTraceProjectors.projector"]
name_checks = read(D / "audit-name-checks.json")
assert name_checks["all_supplement_roots_present"]
assert set(name_checks["exclusions"]) == set(forbidden + direction_forbidden)
assert set(name_checks["exclusions_present"]) | set(name_checks["exclusions_not_imported"]) == set(name_checks["exclusions"])
assert not set(name_checks["exclusions_present"]) & set(name_checks["exclusions_not_imported"])
specs = {}
for family, target in (("PairingMember", "compact"), ("NoncompactPairingMember", "noncompact")):
    prefix = "Concise." + family + "."
    recovery = "Concise." + ("PairingRecovery.compact" if target == "compact" else "NoncompactPairing.noncompact")
    common = ["Concise.CubicSolution." + target + "_kernel_of_accepted",
              "Concise.CubicSolution.permutation_of_accepted",
              "Concise.ConstructiveCertifiedSoundness.legacy_checked_sound",
              recovery + "_kernel_pairing_unique"]
    specs[prefix + "pairing_unique_of_accepted"] = (common, forbidden + direction_forbidden)
    specs[prefix + "pairing_exists_unique_of_accepted"] = (common + [prefix + "pairing_unique_of_accepted"], forbidden + direction_forbidden)
    specs[prefix + "pairing_of_member"] = (common + [prefix + "pairing_exists_unique_of_accepted", "Concise.SolutionMembership.proofMember_checked"], forbidden + direction_forbidden)
for target, prefix, required in (
    ("compact", "Concise.PairingRecovery.", ["Concise.PairingRecovery.form_eq_of_affine_diagonal", "Concise.PairingRecovery.real_cube_injective"]),
    ("noncompact", "Concise.NoncompactPairing.", ["Concise.NoncompactPairing.form_eq_of_ball_diagonal", "Concise.NoncompactPairing.opposite_scales_in_ball", "Concise.PairingRecovery.real_cube_injective"])):
    unique = prefix + target + "_kernel_pairing_unique"
    exists_unique = prefix + target + "_kernel_pairing_exists_unique"
    specs[unique] = (required, direction_forbidden + ["sorryAx"])
    specs[exists_unique] = (required + [unique], direction_forbidden + ["sorryAx"])

def parents(root, first="full"):
    parent = {root: None}
    pending = deque([root])
    while pending:
        name = pending.popleft()
        row = graph[name]
        edges = row["dependencies"] if name != root or first == "full" else row[first + "_references"]
        for dependency in edges:
            assert dependency in graph, dependency
            if dependency not in parent:
                parent[dependency] = name
                pending.append(dependency)
    return parent

def edge_kind(source, target):
    row = graph[source]
    labels = [kind for kind in ("type", "body") if target in row[kind + "_references"]]
    return "+".join(labels) if labels else "inductive-constructor"

def path(parent, target):
    if target not in parent:
        return []
    names = []
    cursor = target
    while cursor is not None:
        names.append(cursor)
        cursor = parent[cursor]
    names.reverse()
    return [{"source": left, "edge": edge_kind(left, right), "target": right}
            for left, right in zip(names, names[1:])]

routes = []
for root, (required, excluded) in specs.items():
    full, types, bodies = (parents(root, mode) for mode in ("full", "type", "body"))
    missing = sorted(set(required) - full.keys())
    found = [{"target": name, "full_path": path(full, name),
              "reachable_from_root_type": name in types,
              "reachable_from_root_body": name in bodies,
              "type_entry_path": path(types, name), "body_entry_path": path(bodies, name)}
             for name in excluded if name in full]
    routes.append({"root": root, "full_imported_closure_count": len(full),
                   "type_entry_closure_count": len(types), "body_entry_closure_count": len(bodies),
                   "required_paths": [{"target": n, "path": path(full, n)} for n in required],
                   "required_missing": missing, "forbidden_found": found,
                   "forbidden_absent": sorted(set(excluded) - full.keys()),
                   "passed_full_exclusions": not missing and not found})
assert len(routes) == 10
assert all(row["passed_full_exclusions"] for row in routes), "Required route or exclusion failed"
result = {"status": "passed", "roots": routes, "coefficient_route_forbidden": forbidden,
          "pairing_direction_forbidden": direction_forbidden,
          "source_sha256": sha(D / "NoncompactPairingMember.lean"),
          "artifact_sha256": sha(D / "NoncompactPairingMember.olean"),
          "full_graph_sha256": sha(D / "full-graph.json"), "owned_axioms_sha256": sha(D / "owned-axioms.json"),
          "audit_result_sha256": sha(D / "audit-2-result.json"),
          "name_checks_sha256": sha(D / "audit-name-checks.json"),
          "scope": "Full imported checked-kernel closure including TYPE and BODY references, separately classified at root entry. Six arbitrary accepted/member roots exclude fixed certificate and independent cubic suppliers. All ten pairing roots exclude projected/quadrance/pointLineSpread/projector, so the recovered pairing precedes those readouts at declaration-dependency level. Existing whole-history diagnostic is deliberately not duplicated or claimed independent. An excluded declaration in an unimported module cannot occur in the checked closure and is explicitly recorded as not imported."}
(D / "routes.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": "passed", "graph_nodes": len(graph), "owned": axes["owned_count"],
                  "routes": [{"root": r["root"], "passed": r["passed_full_exclusions"]} for r in routes]}, indent=2))
