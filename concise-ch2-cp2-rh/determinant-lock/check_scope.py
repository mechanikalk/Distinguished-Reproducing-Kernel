"""Compare the determinant map with manuscript items 151 and 279."""
import argparse
import csv
import hashlib
import io
import json
from replay_lock import ROOT, SAVED, require

BASELINE = ROOT / "verification/trace-closure/claims.tsv"
ITEMS = {
    "151": ("Shared-determinant quotient", "partial",
            ["same_image", "range_iff", "lift_iff", "kernel_product"],
            "Fibres differ by a unique sixth-root phase. A locked pair lifts exactly when the "
            "common determinant has a norm-one sixth root.",
            "Existence of sixth roots for all such determinants on the recovered axis remains open."),
    "279": ("Finite determinant-lock map", "internal",
            ["determinant_lock", "phi_product", "image", "kernel_iff", "kernel_parameters",
             "kernel_unique", "kernel_product", "four_field", "four_standard", "four_obstruction",
             "recovered_four", "kernel_bridge", "two_lifts"],
            "The map preserves products and locks the two determinants. Its kernel parameters "
            "are precisely the norm-one sixth roots. Includes a four-element field example.",
            "Coordinate proof for arbitrary scalar operations satisfying the displayed laws. "
            "No external finite-field library or general surjectivity claim."),
}


def table(rows):
    text = io.StringIO()
    csv.writer(text, delimiter="\t", lineterminator="\n").writerows(rows)
    return text.getvalue().encode()


def scope(entries):
    require(hashlib.sha256(BASELINE.read_bytes()).hexdigest() ==
            "5cc6e5dcfd1fbc5b847f0fc740535cd88d0ff6064b7eb14fcd581c6b80b81162", "Changed baseline")
    head, *rows = csv.reader(BASELINE.read_text().splitlines(), delimiter="\t")
    head.insert(-2, "determinant_lock")
    by_name = {v["name"]: v for v in entries}
    change = [["key", "comparison", "theorems", "internal_result", "boundary"]]
    for row in rows:
        key = row[0]
        row.insert(-2, ITEMS[key][1] if key in ITEMS else "-")
        if key not in ITEMS:
            continue
        title, status, targets, result, boundary = ITEMS[key]
        require(row[2:4] == ["assertion", title] and row[-1] == "not-assessed", "Wrong source item")
        for name in targets:
            entry = by_name[name]
            require(entry["kind"] == "theorem" and {"lock_all", "selected_lock", "closed_lock"}
                    <= set(entry["in_groups"]), "Unrecorded proof " + name)
        change.append([key, status, ",".join("Lock." + n for n in targets), result, boundary])
        row[-2] = "mapped"
    require([r[0] for r in change[1:]] == list(ITEMS), "Missing items")
    assertions = [r for r in rows if r[2] == "assertion"]
    missing = [r[0] for r in assertions if r[-2] == "unmapped"]
    require(len(assertions) == 198 and missing == ["174", "302"] and
            sum(r[-2] == "mapped" for r in assertions) == 196, "Wrong coverage")
    return {"claims.tsv": table([head, *rows]), "comparisons.tsv": table(change)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    records = json.loads((SAVED / "inventory.json").read_bytes())
    for name, result in scope(records).items():
        if args.write:
            (SAVED / name).write_bytes(result)
        require((SAVED / name).read_bytes() == result, "Stale " + name)
    print("Checked the determinant comparisons. 196 of 198 assertions have mappings including partial results.")
