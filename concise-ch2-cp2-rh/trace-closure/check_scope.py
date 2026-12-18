"""Match manuscript items 242 through 246 to proofs over the recovered scalar axis."""
import argparse
import csv
import hashlib
import io
import json
from replay_trace import ROOT, SAVED, require

BASELINE = ROOT / "verification/trace-pivot/claims.tsv"
ITEMS = {
    "242": ("Newton trace--minor identities", ["matrix_newton", "principal_coefficient", "newton_minors"],
            "Newton equations with the signed sums of actual principal minors."),
    "243": ("First Newton closures", ["first_four"],
            "The first four equations with the constant term evaluated."),
    "244": ("Cayley--Hamilton trace closure",
            ["characteristic", "positive_steps", "cayley_hamilton", "matrix_recurrence"],
            "Characteristic coefficients annihilate the matrix and give the trace recurrence."),
    "245": ("Finite trace closure", ["matrix_finite", "coeff_order", "powers_order"],
            "The first N traces determine all coefficients and traces independently of label order."),
    "246": ("Denominator-cleared finite closure",
            ["coefficient_solve", "polynomial_newton", "polynomial_trace", "matrix_polynomial"],
            "Integer polynomial equations and reconstruction using only divisors 1 through N."),
}


def table(rows):
    text = io.StringIO()
    csv.writer(text, delimiter="\t", lineterminator="\n").writerows(rows)
    return text.getvalue().encode()


def scope(entries):
    require(hashlib.sha256(BASELINE.read_bytes()).hexdigest() ==
            "4cf51e89de183273497c1cc9cc2b916c37f4a790f34336f7d845252d5196f88c", "Changed baseline")
    head, *rows = csv.reader(BASELINE.read_text().splitlines(), delimiter="\t")
    head.insert(-2, "trace_closure")
    by_name = {v["name"]: v for v in entries}
    change = [["key", "comparison", "theorems", "internal_result", "boundary"]]
    for row in rows:
        key = row[0]
        row.insert(-2, "internal" if key in ITEMS else "-")
        if key not in ITEMS:
            continue
        title, targets, result = ITEMS[key]
        require(row[2:4] == ["assertion", title] and row[-1] == "not-assessed", "Wrong source item")
        for name in targets:
            entry = by_name[name]
            require(entry["kind"] == "theorem" and {"trace_all", "selected_traces", "closed_traces"}
                    <= set(entry["in_groups"]), "Unrecorded proof " + name)
        change.append([key, "internal", ",".join("TraceClosure." + n for n in targets), result,
                       "Recovered scalar rows. No external field identification."])
        row[-2] = "mapped"
    require([r[0] for r in change[1:]] == list(ITEMS), "Missing items")
    assertions = [r for r in rows if r[2] == "assertion"]
    missing = [r[0] for r in assertions if r[-2] == "unmapped"]
    require(len(assertions) == 198 and missing == ["174", "279", "302"] and
            sum(r[-2] == "mapped" for r in assertions) == 195, "Wrong coverage")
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
    print("Checked five internal results. 195 of 198 assertions have mappings including partial results.")
