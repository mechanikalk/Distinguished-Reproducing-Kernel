"""Check the reviewed premise contract against Lean's elaborated environment.

The raw graph is traversed without filtering library constants. Only the
presentation is reduced to project dependencies; foundational axioms are
collected from the full graph. This is not a semantic physical-identification
test: definitions still need the source review in docs/premise-audit.md.
"""
import json
import hashlib
import re
from datetime import datetime, timezone

if not __debug__:
    raise RuntimeError("Run the premise audit without Python optimization.")


def math_source_hashes(root):
    paths = [root / "YangMills.lean", *sorted((root / "YangMills").rglob("*.lean"))]
    for path in paths:
        assert path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root), path
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def build_report(raw, allowed_axioms):
    assert not raw["loaded_project_axioms"], ("Loaded project axioms", raw["loaded_project_axioms"])
    graph = {node["name"]: node for node in raw["graph"]}
    assert len(graph) == len(raw["graph"]), "Duplicate dependency nodes"
    missing = [n for n, info in graph.items() if info["kind"] == "missing"]
    assert not missing, ("Missing checked constants", missing)

    def closure(root):
        pending, seen = [root], set()
        while pending:
            name = pending.pop()
            if name not in seen:
                seen.add(name)
                pending.extend(graph[name]["dependencies"])
        return seen

    axioms = sorted(n for n, info in graph.items() if info["kind"] == "axiom")
    assert set(axioms) <= allowed_axioms, ("Unexpected transitive axioms", axioms)
    roots = {}
    for declaration in raw["declarations"]:
        name = declaration["name"]
        used = closure(name)
        roots[name] = {
            **declaration,
            "kernel_type_sha256": hashlib.sha256(declaration["kernel_type"].encode()).hexdigest(),
            "proof_arguments": [b for b in declaration["binders"] if b["proposition"]],
            "dependency_count": len(used),
            "project_dependencies": sorted(n for n in used if graph[n]["project"]),
            "axioms": sorted(n for n in used if graph[n]["kind"] == "axiom"),
        }
    assert set(roots) == set(raw["roots"]), "Incomplete theorem type report"
    local = sorted(raw["yang_mills_declarations"])
    assert set(local) <= graph.keys(), "Unaudited downstream declaration"
    # Every local theorem, including generated auxiliaries, must either be an
    # explicitly listed endpoint or a compiler-generated equation/proof.
    auxiliary = []
    for name in raw["yang_mills_theorems"]:
        if name not in roots:
            assert any(marker in name for marker in ["._proof_", ".eq_", "._simp_"]), \
                ("Unlisted theorem", name)
            auxiliary.append(name)
    return {
        "status": "passed",
        "method": "Full checked type-and-value dependency closure; elaborated root binders; manual definition review",
        "limitations": "Chosen constructions are not physical identifications; nested conditions remain in the full types.",
        "checked_constants": len(graph),
        "project_constants": sum(info["project"] for info in graph.values()),
        "axioms": axioms,
        "loaded_project_axioms": raw["loaded_project_axioms"],
        "yang_mills_modules": sorted(raw["yang_mills_modules"]),
        "yang_mills_declarations": local,
        "generated_theorems": sorted(auxiliary),
        "roots": roots,
    }


def contract_of(report):
    """Reviewable expected interfaces and project dependencies, not proof bodies."""
    return {
        "math_source_hashes": report["math_source_hashes"],
        "yang_mills_declarations": report["yang_mills_declarations"],
        "theorems": {
            name: {key: entry[key] for key in
                   ["type", "kernel_type_sha256", "binders", "project_dependencies"]}
            for name, entry in report["roots"].items() if name.startswith("YangMills.")
        },
    }


def verify(root, names, allowed_axioms):
    raw = json.loads((root / "tmp/premise-graph.json").read_text())
    assert set(raw["roots"]) == set(names), "Premise and axiom root inventories differ"
    report = build_report(raw, allowed_axioms)
    report["math_source_hashes"] = math_source_hashes(root)
    report["verified_at"] = datetime.now(timezone.utc).isoformat()
    report["project_root"] = str(root)
    expected_modules = {p.removesuffix(".lean").replace("/", ".")
                        for p in report["math_source_hashes"]}
    assert set(report["yang_mills_modules"]) == expected_modules, "Unaudited downstream source module"
    expected = json.loads((root / "checks/premise-contract.json").read_text())
    actual = contract_of(report)
    changed = sorted(n for n in set(expected["theorems"]) | set(actual["theorems"])
                     if expected["theorems"].get(n) != actual["theorems"].get(n))
    assert actual == expected, (
        "Premise contract changed; review types, structure fields and dependencies before updating it",
        changed, set(expected["yang_mills_declarations"]) ^ set(actual["yang_mills_declarations"]),
        "source changes" if expected["math_source_hashes"] != actual["math_source_hashes"] else "")
    (root / "verification/premises.json").write_text(json.dumps(report, indent=2) + "\n")
    return {
        "status": "passed", "theorem_types": len(report["roots"]),
        "downstream_types": len(actual["theorems"]),
        "typed_contracts": len(re.findall(r"^example\b",
            (root / "checks/NoPremiseContracts.lean").read_text(), re.M)),
        "checked_constants": report["checked_constants"],
        "project_constants": report["project_constants"],
        "downstream_declarations": len(report["yang_mills_declarations"]),
        "generated_theorems": len(report["generated_theorems"]),
        "report": "verification/premises.json",
        "review": "docs/premise-audit.md",
    }
