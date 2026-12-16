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
assert axes["status"] == "passed" and axes["owned_count"] == len(axes["rows"]) == 6
assert all(row["equal"] and row["builtin_axioms"] == row["memoized_axioms"] for row in axes["rows"])
assert read(D / "audit-4-result.json")["returncode"] == 0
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
common = ["Concise.CubicSolution.compact_kernel_of_accepted",
          "Concise.CubicSolution.permutation_of_accepted",
          "Concise.ConstructiveCertifiedSoundness.legacy_checked_sound",
          "Concise.PairingRecovery.compact_kernel_pairing_unique"]
N = "Concise.PairingMember."
specs = {
    N + "pairing_unique_of_accepted": common,
    N + "pairing_exists_unique_of_accepted": common + [N + "pairing_unique_of_accepted"],
    N + "pairing_of_member": common + [N + "pairing_exists_unique_of_accepted",
                                        "Concise.SolutionMembership.proofMember_checked"],
    N + "pairing_member_history": common + [N + "pairing_of_member", "Concise.MemberGeometry.packet_history",
                                            "Concise.SolutionMembership.proofMember_checked"],
}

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
    full, types, bodies = (parents(root, mode) for mode in ("full", "type", "body"))
    missing = sorted(set(required) - full.keys())
    found = [{"target": name, "full_path": path(full, name),
              "reachable_from_root_type": name in types,
              "reachable_from_root_body": name in bodies,
              "type_entry_path": path(types, name), "body_entry_path": path(bodies, name)}
             for name in forbidden if name in full]
    routes.append({"root": root, "full_imported_closure_count": len(full),
                   "type_entry_closure_count": len(types), "body_entry_closure_count": len(bodies),
                   "required_paths": [{"target": n, "path": path(full, n)} for n in required],
                   "required_missing": missing, "forbidden_found": found,
                   "forbidden_absent": sorted(set(forbidden) - full.keys()),
                   "passed_full_exclusions": not missing and not found})
generic = routes[:3]
assert all(row["passed_full_exclusions"] for row in generic), "Arbitrary accepted-code/member routes use a prohibited supplier"
status = "passed" if all(row["passed_full_exclusions"] for row in routes) else "accepted-and-member-routes-passed-history-context-dependency-recorded"
result = {"status": status, "roots": routes, "forbidden": forbidden,
          "source_sha256": sha(D / "PairingMember.lean"), "artifact_sha256": sha(D / "PairingMember.olean"),
          "full_graph_sha256": sha(D / "full-graph.json"), "owned_axioms_sha256": sha(D / "owned-axioms.json"),
          "audit_result_sha256": sha(D / "audit-4-result.json"),
          "scope": "Full imported checked-kernel closure, including declaration TYPE and BODY references. TYPE/BODY entry classifications are recorded separately; a BODY can itself contain binder-type annotations. No reachable supplier is silently pruned. The two arbitrary accepted-code roots and the bare ProofMember root must pass every exclusion. Any optional whole-history context dependency is recorded explicitly and prevents a global exclusion claim."}
(D / "routes.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": status, "graph_nodes": len(graph), "owned": axes["owned_count"],
                  "routes": [{"root": r["root"], "passed": r["passed_full_exclusions"],
                              "forbidden_found": [x["target"] for x in r["forbidden_found"]]}
                             for r in routes]}, indent=2))
