"""Verify the new matrix proofs against the historical statements and manuscript index."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import re
from replay_pivot import ROOT, NS, TARGET, JOINT, SOURCE, OUT, declarations, inventory, require

EVIDENCE = ROOT / "verification/trace-pivot"
BASELINE = ROOT / "verification/axisread/claims.tsv"
PREVIOUS = ROOT / "verification/opposed/kernel.json.gz"
RH = JOINT + "RH."
ITEM = "305"
PROOFS = ["scaled_trace", "trace_obstruction", "denominator", "resolvent", "nonsingular",
          "product_names", "every_size", "identity_example", "selected_inverse", "closed_inverse"]


def table(rows):
    text = io.StringIO()
    csv.writer(text, delimiter="\t", lineterminator="\n").writerows(rows)
    return text.getvalue().encode()


def closure(data, root):
    todo, seen = [root], set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(data[name][3])
    return seen


def claims():
    require(hashlib.sha256(BASELINE.read_bytes()).hexdigest() ==
            "3e309438a09ade1f814f7c4e5690e7b131ec563187df019dc337cb02a958387f", "Earlier claims changed")
    with BASELINE.open() as stream:
        head, *rows = list(csv.reader(stream, delimiter="\t"))
    require(head[-2:] == ["internal_comparison", "exact_source_status"], "Unexpected scope columns")
    changes = [r for r in rows if r[0] == ITEM]
    require(len(changes) == 1 and changes[0][2:4] == ["assertion",
        "Nonsingularity from the trace-shifted quadratic"] and changes[0][-2] == "unmapped", "Wrong source item")
    for row in rows:
        row.insert(-2, "internal" if row[0] == ITEM else "-")
        if row[0] == ITEM:
            row[-2] = "mapped"
    head.insert(-2, "trace_pivot")
    assertions = [r for r in rows if r[2] == "assertion"]
    missing = [r[0] for r in assertions if r[-2] == "unmapped"]
    require(len(assertions) == 198 and missing == ["174", "244", "245", "246", "279", "302"],
            "Changed coverage")
    return table([head, *rows]), dict(named_assertions=len(assertions),
        mapped_including_partial=sum(r[-2] == "mapped" for r in assertions), unmapped=missing)


def check_dependencies(data, args, groups):
    core = closure(data, NS + "nonsingular")
    main = closure(data, TARGET)
    closed = closure(data, NS + "closed_inverse")
    short = {n.split(".")[-1] for n in core}
    require(not short.intersection({"Nat", "Fin", "List", "DistinctAxis", "rax_solution", "hs_member",
                                     "hs_member_rule", "opposed_inputs", "sgl_frame", "Classical"}),
            "Unexpected scalar or selection premise in the matrix lemma")
    require({"scaled_trace", "pivot_scaled", "pivot_trace", "scan", "count_add", "roc_live", "am_inverse",
             "total_pick", "expand", "trace_obstruction", "denominator", "resolvent", "two_sided",
             "IndexSum", "quadratic", "IntrinsicSum", "am_mul"} <= short, "Missing algebra step")
    require(core <= main <= closed and {NS + "every_size", NS + "identity_example", RH + "opposed_inputs",
            RH + "opposed_all", JOINT + "hs_member_rule", RH + "incidence_equation"} <= main,
            "Missing selection or nonvacuity")
    require(RH + "opposed_exists" in closed and RH + "opposed_exists" not in main,
            "Closed realization used in general theorem")
    require(args[TARGET][1] == args[RH + "opposed_inputs"][1], "New proof premise at selected_inverse")
    require(not [a for a in args[NS + "closed_inverse"][1] if a[1]], "Closed result is conditional")
    require([a[0] for a in args[NS + "nonsingular"][1] if a[1]] == ["w", "all", "q", "live"],
            "Unexpected matrix premises")
    require("IndexProduct" in {n.split(".")[-1] for n in data[NS + "product_names"][4]},
            "Missing product comparison")
    require(groups[1][:3] == ["nonsingular", len(core), sum(data[n][1] == "theorem" for n in core)],
            "Wrong direct replay")
    return len(core), len(main), len(closed)


def saved(directory):
    source = SOURCE.read_bytes()
    names = declarations(source.decode())
    old = (ROOT / "opposed/RHOpposed.lean").read_text().split("theorem opposed_inputs (h : ")[1].split(") :\n")[0]
    require("theorem selected_inverse (h : " + old + ") :\n" in source.decode(), "Changed evaluation")
    raw = gzip.decompress((directory / "kernel.json.gz").read_bytes())
    report = inventory(raw, source, names)
    require(report == (directory / "inventory.json").read_bytes(), "Stale replay inventory")
    rows, binders, groups, recursors, count = json.loads(raw)
    data = {row[0]: row for row in rows}
    args = {row[0]: row for row in binders}
    earlier = gzip.decompress(PREVIOUS.read_bytes())
    require(hashlib.sha256(earlier).hexdigest() ==
        "b16713f454caec2a9c951dabc766ebbfc2151d771a9bf42cd3d8b82700377ab7", "Changed opposed ledger")
    prior, proofs, *_ = json.loads(earlier)
    require(all(data.get(r[0]) == r for r in prior) and all(args.get(r[0]) == r for r in proofs),
            "Mismatch in earlier statements or dependencies")
    require(all(NS + n in args for n in PROOFS), "Missing comparison proof")
    require(all(RH + name in args for name in re.findall(r"^theorem (\w+)",
            (ROOT / "checkpoint/RHBeforeSelection.lean").read_text(), re.M)), "Missing direct comparison")
    algebra, main, closed = check_dependencies(data, args, groups)
    mapping, scope = claims()
    summary = dict(declarations=len(data),extra_recursors=recursors,recorded_statements=count,
                   earlier_statements=len(proofs),matrix_declarations=algebra,selection_declarations=main,
                   example_declarations=closed,new_source=json.loads(report)["source_counts"],scope=scope)
    comparison = [["key", "comparison", "theorems", "internal_result", "boundary"],
        [ITEM, "internal", ",".join("TracePivot." + p for p in PROOFS),
         "A trace-shifted square equal to a nonzero scalar identity gives a two-sided inverse at every finite size.",
         "Recovered scalar rows. Identification with an external complex field is outside this theorem."]]
    return {"claims.tsv": mapping, "comparisons.tsv": table(comparison),
            "totals.json": (json.dumps(summary, indent=2) + "\n").encode()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--publish", action="store_true", help="copy the completed local replay to verification")
    mode.add_argument("--compare", action="store_true", help="match fresh and archived joint checks")
    options = parser.parse_args()
    if options.publish:
        outputs = saved(OUT)
        EVIDENCE.mkdir(parents=True, exist_ok=True)
        for name in ["inventory.json", "kernel.json.gz"]:
            (EVIDENCE / name).write_bytes((OUT / name).read_bytes())
        for name, contents in outputs.items():
            (EVIDENCE / name).write_bytes(contents)
    if options.compare:
        require((OUT / "inventory.json").read_bytes() == (EVIDENCE / "inventory.json").read_bytes(),
                "Local replay differs from published inventory")
        require(gzip.decompress((OUT / "kernel.json.gz").read_bytes()) ==
                gzip.decompress((EVIDENCE / "kernel.json.gz").read_bytes()), "Local replay differs")
    for name, contents in saved(EVIDENCE).items():
        require((EVIDENCE / name).read_bytes() == contents, "Stale " + name)
    print("Verified the joint proof inventory, recovered matrix arithmetic and comparison for item 305.")


if __name__ == "__main__":
    main()
