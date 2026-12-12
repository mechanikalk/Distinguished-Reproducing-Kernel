"""Reconstruct frozen mathematical route contracts; retain full/local distinctions."""
from pathlib import Path
import hashlib
import json

D = Path(__file__).resolve().parent
Q = D.parent
R = D.parents[2]
C = R / "verification/work-construction-validity"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
origins = {}

def read(p):
    origins[str(p.relative_to(R))] = sha(p)
    return json.loads(p.read_text())

local = {r["name"]: r for r in read(D / "local-references-raw.json")}
inventory = {r["name"]: r for r in read(D / "expected-inventory.json")}
specs = {}

def add(root, required=(), forbidden=(), prefixes=(), direct=(), diagnostic=False, origin=""):
    assert root in inventory, root
    row = specs.setdefault(root, {"root": root, "full_required": set(), "full_forbidden": set(),
        "forbidden_prefixes": set(), "direct_body": set(), "diagnostic_only": False, "origins": []})
    row["full_required"].update(required)
    row["full_forbidden"].update(forbidden)
    row["forbidden_prefixes"].update(prefixes)
    row["direct_body"].update(direct)
    row["diagnostic_only"] |= diagnostic
    if origin and origin not in row["origins"]:
        row["origins"].append(origin)

p = C / "pairing-member/routes.json"
j = read(p)
for row in j["roots"]:
    add(row["root"], [x["target"] for x in row["required_paths"]], j["forbidden"],
        diagnostic=row["root"].endswith("pairing_member_history"), origin=str(p.relative_to(R)))

p = Q / "noncompact-member/routes.json"
j = read(p)
for row in j["roots"]:
    add(row["root"], [x["target"] for x in row["required_paths"]], row["forbidden_absent"], origin=str(p.relative_to(R)))

p = Q / "phase-recovery/owned-audit.json"
j = read(p)
for row in j["rows"]:
    add(row["name"], forbidden=j["old_hermitian_uniqueness_suppliers_absent"], origin=str(p.relative_to(R)))
projection = ["Concise.GenericTraceProjectors." + s for s in ("projector", "rankOne", "functional", "centered")]
for row in j["core_no_projection_routes"]:
    add(row["root"], forbidden=projection, prefixes=["Concise.QuadranceSpread.", "Concise.TraceProjectors."], origin=str(p.relative_to(R)))
for row in j["routes"]:
    add(row["root"], required=row["required_present"], origin=str(p.relative_to(R)))

p = Q / "phase-member/routes.json"
j = read(p)
for row in j["roots"]:
    add(row["root"], [x["target"] for x in row["required_paths"]], row["forbidden_absent"],
        j["pairing_direction_forbidden_prefixes"] if row["pairing_precedes_readout_core"] else [], origin=str(p.relative_to(R)))

# The actual projection/readout consequences must use the recovered form.
for family, face in (("PairingRecovery", "compact"), ("NoncompactPairing", "noncompact")):
    prefix = "Concise." + family + "."
    unique = prefix + face + "_kernel_pairing_unique"
    for tail, required in (("projection_exists_unique", ["Concise.QuadranceSpread.projection_exists_unique"]),
                           ("quadrance_spread", ["Concise.GenericTraceProjectors.projector_action"])):
        root = prefix + face + "_kernel_" + tail
        add(root, [unique] + required, direct=[unique], origin="Reviewed literal recovery corollary bodies")

# Preserve the exact original bridge bans, migrating only the private owner-name.
contracts = read(C / "next-lower-validity-review/contracts.json")
rename = contracts["private_rename"]
p = C / "concise-audit/route-specs.json"
j = read(p)
for row in j["routes"]:
    if row["root"].startswith("Concise.IncidenceValidity."):
        add(row["root"], [rename.get(n, n) for n in row["required"]], row["forbidden"], origin=str(p.relative_to(R)))
for root, item in inventory.items():
    if item["module"] in ("Concise.IncidenceValidityBase", "Concise.IncidenceValidity"):
        add(root, forbidden=j["old_validity_suppliers"] + j["fixed_certificate_suppliers"], origin=str(p.relative_to(R)))

p = Q / "checker/lower-checker-contract.json"
j = read(p)
for root, row in j["new_lower_data_specs"].items():
    add(root, row["required"], row["forbidden"], row["forbidden_prefixes"], row["direct_body"], origin=str(p.relative_to(R)))

# Source-level direct membership suppliers, independent of observed graph paths.
for family in ("PairingMember", "NoncompactPairingMember"):
    p = "Concise." + family + "."
    add(p + "pairing_of_member", direct=[p + "pairing_exists_unique_of_accepted", "Concise.SolutionMembership.proofMember_checked"], origin="Reviewed bare-member wrapper bodies")
add("Concise.PairingMember.pairing_member_history", direct=["Concise.PairingMember.pairing_of_member", "Concise.MemberGeometry.packet_history"], origin="Reviewed exact same-packet history body")
members = {"compatible_iff_kernel_of_member": "compatible_iff_kernel_of_accepted",
    "pairing_of_member": "pairing_classification_of_accepted",
    "normalized_exists_unique_of_member": "normalized_exists_unique_of_accepted",
    "normalized_pairing_of_member": "pairing_normalized_of_accepted",
    "normalized_hermitian_of_member": "normalized_hermitian_of_accepted",
    "projector_of_member": "projector_of_accepted",
    "projection_exists_unique_of_member": "projection_exists_unique_of_accepted",
    "quadrance_spread_of_member": "quadrance_spread_of_accepted"}
for name, accepted in members.items():
    add("Concise.PhasePairingMember." + name,
        direct=["Concise.PhasePairingMember." + accepted, "Concise.SolutionMembership.proofMember_checked"],
        origin="Reviewed same-face phase member wrapper bodies")

rows = []
for root, row in sorted(specs.items()):
    for key in ("full_required", "full_forbidden", "forbidden_prefixes", "direct_body"):
        row[key] = sorted(row[key])
    row["required"] = [n for n in row["full_required"] if n in local]
    row["external_required"] = [n for n in row["full_required"] if n not in local]
    row["forbidden"] = [n for n in row["full_forbidden"] if n in local]
    row["external_forbidden"] = [n for n in row["full_forbidden"] if n not in local]
    assert all(n in local for n in row["direct_body"]), root
    row["module"] = inventory[root]["module"]
    row["group"] = ("lower_data" if root in contracts["allowed_changed_bodies"] else
                    "incidence_bridge" if inventory[root]["module"] in ("Concise.IncidenceValidity", "Concise.IncidenceValidityBase")
                    else "kernel_pairing")
    row["expected_full_diagnostic_found"] = ["Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis"] if row["diagnostic_only"] else []
    rows.append(row)
assert len(rows) == 73 and sum(r["diagnostic_only"] for r in rows) == 1
result = {"status": "prepared-for-fresh-full-imported-replay", "rows": rows,
          "local_graph_sha256": sha(D / "local-references-raw.json"),
          "expected_inventory_sha256": sha(D / "expected-inventory.json"), "frozen_origins": origins,
          "scope": "required/direct_body/forbidden are local-vertex contracts; full_required/full_forbidden preserve the imported proof contracts. All requirements and direct-body requirements are enforced even for the one history diagnostic. Its exact known full forbidden intersection is retained and checked separately. Prefix bans retain their exact scope."}
(D / "route-specs.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"routes": len(rows), "groups": {g: sum(r["group"] == g for r in rows)
                 for g in ("kernel_pairing", "incidence_bridge", "lower_data")},
                 "diagnostics": sum(r["diagnostic_only"] for r in rows)}, indent=2))
