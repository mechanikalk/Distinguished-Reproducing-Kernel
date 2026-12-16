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
assert axes["status"] == "passed" and axes["owned_count"] == len(axes["rows"]) == 18
assert all(row["equal"] and row["builtin_axioms"] == row["memoized_axioms"] for row in axes["rows"])
assert read(D / "audit-1-result.json")["returncode"] == 0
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
legacy_forbidden = ["Concise.PairingRecovery.compact_kernel_pairing_unique",
                    "Concise.PairingRecovery.compact_kernel_pairing_exists_unique",
                    "Concise.PairingRecovery.real_cube_injective",
                    "Concise.NoncompactPairing.noncompact_kernel_pairing_unique",
                    "Concise.NoncompactPairing.noncompact_kernel_pairing_exists_unique"]
direction_forbidden = ["Concise.QuadranceSpread.projected", "Concise.QuadranceSpread.quadrance",
                       "Concise.QuadranceSpread.pointLineSpread", "Concise.GenericTraceProjectors.projector",
                       "Concise.GenericTraceProjectors.functional", "Concise.GenericTraceProjectors.rankOne",
                       "Concise.GenericTraceProjectors.centered"]
direction_prefixes = ["Concise.QuadranceSpread.", "Concise.TraceProjectors."]
name_checks = read(D / "audit-name-checks.json")
assert name_checks["all_supplement_roots_present"]
assert set(name_checks["exclusions"]) == set(forbidden + direction_forbidden + legacy_forbidden)
assert set(name_checks["exclusions_present"]) | set(name_checks["exclusions_not_imported"]) == set(name_checks["exclusions"])
assert not set(name_checks["exclusions_present"]) & set(name_checks["exclusions_not_imported"])
common = ["Concise.CubicSolution.compact_kernel_of_accepted",
          "Concise.CubicSolution.noncompact_kernel_of_accepted",
          "Concise.CubicSolution.permutation_of_accepted",
          "Concise.ConstructiveCertifiedSoundness.legacy_checked_sound"]
N = "Concise.PhasePairingMember."
P = "Concise.PhaseRecovery."
accepted = {
    "compatible_iff_kernel_of_accepted": [],
    "pairing_classification_of_accepted": [P + "kernel_pairing_classification"],
    "pairing_normalized_of_accepted": [P + "kernel_pairing_normalized"],
    "normalized_hermitian_of_accepted": [P + "kernel_normalized_hermitian"],
    "projector_of_accepted": [P + "kernel_projector"],
    "projection_exists_unique_of_accepted": [P + "kernel_projection_exists_unique"],
    "quadrance_spread_of_accepted": [P + "kernel_quadrance_spread"],
    "normalized_exists_unique_of_accepted": [P + "kernel_compatible_of_phase", N + "pairing_normalized_of_accepted"],
}
member = {
    "compatible_iff_kernel_of_member": "compatible_iff_kernel_of_accepted",
    "pairing_of_member": "pairing_classification_of_accepted",
    "normalized_exists_unique_of_member": "normalized_exists_unique_of_accepted",
    "normalized_pairing_of_member": "pairing_normalized_of_accepted",
    "normalized_hermitian_of_member": "normalized_hermitian_of_accepted",
    "projector_of_member": "projector_of_accepted",
    "projection_exists_unique_of_member": "projection_exists_unique_of_accepted",
    "quadrance_spread_of_member": "quadrance_spread_of_accepted",
}
geometry_names = {N + k for k in list(accepted) + list(member)
                  if k.startswith(("projector_", "projection_", "quadrance_"))}
specs = {N + k: common + v for k, v in accepted.items()}
specs.update({N + k: common + accepted[v] + [N + v, "Concise.SolutionMembership.proofMember_checked"]
              for k, v in member.items()})
for row in axes["rows"]:
    specs.setdefault(row["name"], [])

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
for root, required in specs.items():
    core = root not in geometry_names
    excluded = forbidden + legacy_forbidden + (direction_forbidden if core else [])
    full, types, bodies = (parents(root, mode) for mode in ("full", "type", "body"))
    missing = sorted(set(required) - full.keys())
    namespace_found = sorted(n for n in full if core and any(n.startswith(p) for p in direction_prefixes))
    found = [{"target": name, "full_path": path(full, name),
              "reachable_from_root_type": name in types,
              "reachable_from_root_body": name in bodies,
              "type_entry_path": path(types, name), "body_entry_path": path(bodies, name)}
             for name in excluded if name in full]
    routes.append({"root": root, "full_imported_closure_count": len(full),
                   "type_entry_closure_count": len(types), "body_entry_closure_count": len(bodies),
                   "required_paths": [{"target": n, "path": path(full, n)} for n in required],
                   "required_missing": missing, "forbidden_found": found,
                   "pairing_precedes_readout_core": core, "forbidden_namespaces_found": namespace_found,
                   "forbidden_absent": sorted(set(excluded) - full.keys()),
                   "passed_full_exclusions": not missing and not found and not namespace_found})
assert len(routes) == 18 and sum(r["pairing_precedes_readout_core"] for r in routes) == 12
assert all(row["passed_full_exclusions"] for row in routes), "Required route or exclusion failed"
result = {"status": "passed", "roots": routes, "coefficient_route_forbidden": forbidden,
          "old_hermitian_uniqueness_forbidden": legacy_forbidden,
          "pairing_direction_forbidden": direction_forbidden,
          "pairing_direction_forbidden_prefixes": direction_prefixes,
          "source_sha256": sha(D / "PhasePairingMember.lean"),
          "artifact_sha256": sha(D / "PhasePairingMember.olean"),
          "full_graph_sha256": sha(D / "full-graph.json"), "owned_axioms_sha256": sha(D / "owned-axioms.json"),
          "audit_result_sha256": sha(D / "audit-1-result.json"),
          "name_checks_sha256": sha(D / "audit-name-checks.json"),
          "scope": "Full imported checked-kernel closure including TYPE and BODY references. All eighteen owned roots exclude fixed cubic certificates, independent cubic suppliers, and old Hermitian pairing uniqueness/real-cube-injectivity proofs. Twelve classification/normalization core owners exclude both readout namespaces and generic projection suppliers; the six actual projection/readout consequence roots appropriately use those constructions. All sixteen named theorem roots must traverse the arbitrary accepted coefficient proof for both Bool faces; all eight member roots also require proofMember_checked. No whole-history or internal geometric encoding claim."}
(D / "routes.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": "passed", "graph_nodes": len(graph), "owned": axes["owned_count"],
                  "core_direction_roots": sum(r["pairing_precedes_readout_core"] for r in routes),
                  "routes": [{"root": r["root"], "passed": r["passed_full_exclusions"]} for r in routes]}, indent=2))
