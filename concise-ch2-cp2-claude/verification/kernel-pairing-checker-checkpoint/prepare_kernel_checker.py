"""Assemble a bounded checker successor from the reviewed lower delta and sealed contracts."""
from pathlib import Path
import ast
import hashlib
import json
import pprint

D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
contract = read(D / "kernel-final-contract.json")
assert contract["status"] == "sealed-canonical-contract"
assert contract["lower_checker_sha256"] == sha(D / "check_concise.lower-staged.py")
assert contract["template_sha256"] == sha(D / "kernel-audit-template.pyfrag")
for relative, digest in contract["inputs_sha256"].items():
    assert sha(D.parent / relative) == digest, relative
source = (D / "check_concise.lower-staged.py").read_text()
before = ast.parse(source)
literal = lambda x: pprint.pformat(x, width=110, sort_dicts=True)
assert source.count("FINAL_SOURCE_COHORT = None\n") == 1
constants = {
    "FINAL_SOURCE_COHORT": sorted(contract["sources_sha256"]),
    "KERNEL_PAIRING_ROUTE_SPECS": contract["route_specs"],
    "KERNEL_PAIRING_OWNED": contract["new_owned_contract"],
    "KERNEL_PAIRING_CENSUS": contract["census"],
    "KERNEL_PAIRING_SCOPE": contract["scope"],
    "KERNEL_PAIRING_IMPORTED_EVIDENCE": contract["frozen_full_imported_route_evidence"],
}
source = source.replace("FINAL_SOURCE_COHORT = None\n", "".join(
    name + " = " + literal(value) + "\n" for name, value in constants.items()), 1)
marker = "def geometric_construction_audit(rows):\n"
assert source.count(marker) == 1
source = source.replace(marker, (D / "kernel-audit-template.pyfrag").read_text() + "\n\n" + marker, 1)
geometry_start = source.index(marker)
geometry_end = source.index("\ndef checker_replacement_audit(", geometry_start)
geometry = source[geometry_start:geometry_end]
marker = "    results = {}\n"
assert geometry.count(marker) == 1
geometry = geometry.replace(marker, """    # Fresh kernel recovery routes precede their geometric readouts; history stays diagnostic.
    for endpoint, config in kernel_pairing_specs(by_name).items():
        if config["diagnostic_only"]:
            continue
        if endpoint in routes:
            raise AuditError(f"Duplicate kernel-pairing construction route: {endpoint}")
        routes[endpoint] = set(config["required"])
        forbidden_routes[endpoint] = config["forbidden_expanded"]
""" + marker, 1)
source = source[:geometry_start] + geometry + source[geometry_end:]
marker = """    result["incidence_validity_audit"] = incidence_validity_audit(
        raw_rows, result["geometric_construction_audit"], result["source_sha256"])
"""
assert source.count(marker) == 1
source = source.replace(marker, marker + """    result["kernel_pairing_audit"] = kernel_pairing_audit(
        raw_rows, result["geometric_construction_audit"], result["source_sha256"])
""", 1)
after = ast.parse(source)
old_functions = {n.name: n for n in before.body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name: n for n in after.body if isinstance(n, ast.FunctionDef)}
assert new_functions.keys() - old_functions.keys() == {"kernel_pairing_specs", "kernel_pairing_audit"}
assert not old_functions.keys() - new_functions.keys()
for name, node in old_functions.items():
    if name not in {"audit", "geometric_construction_audit"}:
        assert ast.dump(node) == ast.dump(new_functions[name]), name
destination = D / "check_concise.py"
destination.write_text(source)
summary = {
    "status": "prepared-private-final-checker", "main_applied": False,
    "checker_sha256": sha(destination), "contract_sha256": sha(D / "kernel-final-contract.json"),
    "lower_checker_sha256": contract["lower_checker_sha256"],
    "new_functions": ["kernel_pairing_audit", "kernel_pairing_specs"],
    "modified_since_lower_functions": ["audit", "geometric_construction_audit"],
    "all_other_function_asts_unchanged_since_lower": True,
    "source_count": len(constants["FINAL_SOURCE_COHORT"]),
    "new_owner_count": len(constants["KERNEL_PAIRING_OWNED"]),
    "ordinary_routes": sum(not x["diagnostic_only"] for x in constants["KERNEL_PAIRING_ROUTE_SPECS"].values()),
    "diagnostic_routes": sum(x["diagnostic_only"] for x in constants["KERNEL_PAIRING_ROUTE_SPECS"].values()),
    "full_main_axiom_audit_claimed": False,
}
(D / "checker-preparation.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
