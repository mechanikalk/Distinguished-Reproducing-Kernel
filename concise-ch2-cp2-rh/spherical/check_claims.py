"""Reconcile the manuscript comparisons against the spherical kernel replay.

The comparison text is a human assessment of a theorem's scope. These checks
verify source identity, citations, grades and dependencies, not equivalence to
an external statement. The historical application fields retain their context.
"""
import argparse
from collections import Counter, defaultdict
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SAVED = ROOT / "verification/spherical"
NS = ("Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar."
      "Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.")
SOURCE = "1aef73aab47bda71feb7458baece979404d6501028500ba556e1641571e1e3b7"
BASELINE = "f204fc1d304fbef724e07d2c89d931c230bae5147a22dc640f2b88b79da82325"
EVIDENCE = "7f1f07c25115cad5e9ff9fe5a608729ce1d503bf3cd397085fdbe480e706c1c6"
COUNTS = {"original", "zonal", "register", "row"}
ADDITIONS = {
    "174": ("Scalar spherical decomposition",
            ["sphere_fixed", "sphere_diagonal", "sphere_solution"],
            "For the finite interlacing labels the trivial weight occurs exactly once "
            "if and only if p = q, with equality and uniqueness taken on recovered rows.",
            "No proof of irreducibility or analytic completeness."),
    "302": ("Four-family selection",
            ["sphere_dimension", "sphere_solution"],
            "On each signed table the successor exponent gives the selected graph "
            "if and only if the dimension agrees with two as a recovered row.",
            "No exclusion of external families and no assertion about measure."),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_table(data):
    return list(csv.DictReader(io.StringIO(data), delimiter="\t"))


def encode_table(rows):
    text = io.StringIO()
    writer = csv.DictWriter(text, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return text.getvalue().encode()


def ledger(path):
    raw = gzip.decompress(path.read_bytes())
    rows, statements, _, _, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    proofs = {r[0] for r in statements}
    require(len(data) == len(rows) and len(proofs) == len(statements) == count,
            "Duplicate or missing ledger rows")
    require({n for n, k, *_ in rows if k == "theorem"} == proofs,
            "The recorded statements differ from the replayed theorems")
    return data, proofs, hashlib.sha256(raw).hexdigest()


def evidence_file(stage):
    if stage == "original":
        return Path("scope/internal.tsv")
    if stage in {"zonal", "register", "row", "packet", "polar", "gauge", "basis"}:
        return Path("scope") / (stage + ".tsv")
    filename = {"probe": "measurements.tsv", "live": "radial.tsv"}.get(stage, "comparisons.tsv")
    return Path("verification") / stage.replace("_", "-") / filename


def baseline(proofs):
    """Rebuild the 25 historical columns from the actual comparison rows."""
    archive = gzip.decompress((ROOT / "scope/source-index.json.gz").read_bytes())
    require(hashlib.sha256(archive).hexdigest() == SOURCE, "Changed manuscript archive")
    items = read_table(json.loads(archive)["source-items.tsv"])
    raw = (ROOT / "verification/determinant-lock/claims.tsv").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == BASELINE, "Changed historical claims")
    claims = read_table(raw.decode())
    sources = {item["key"]: item for item in items}
    require(len(items) == len(sources) == len(claims) == 735, "Unexpected source count")
    for item, row in zip(items, claims, strict=True):
        require(all(item[k] == row[k] for k in ("key", "id", "category", "title")),
                "Changed manuscript item " + item["key"])
        require(item["new_exact_source_status"] == row["exact_source_status"] == "not-assessed",
                "Changed exact source status " + item["key"])

    stages = list(claims[0])[4:-2]
    require(len(stages) == 25, "Unexpected comparison columns")
    comparisons = []
    digest = hashlib.sha256()
    for stage in stages:
        path = evidence_file(stage)
        raw = (ROOT / path).read_bytes()
        digest.update(path.as_posix().encode() + b"\0" + hashlib.sha256(raw).digest())
        grades = defaultdict(list)
        for line, entry in enumerate(read_table(raw.decode()), 2):
            key = entry["key"]
            where = f"{path}:{line}"
            require(key in sources, "Unknown item at " + where)
            if stage == "original":
                require(entry["item_id"] == sources[key]["id"] and
                        entry["source_kind"] == sources[key]["category"],
                        "Wrong original item at " + where)
                names = [entry["theorem"]]
                result, boundary = entry["recovered_statement"], entry["external_correspondence"]
            else:
                names = [NS + name for name in entry["theorems"].split(",")]
                result, boundary = entry["internal_result"], entry["boundary"]
            require(set(names) <= proofs, f"Missing theorem at {where}: {set(names) - proofs}")
            require(result and boundary, "Missing assessment at " + where)
            grade = entry.get("comparison", "counted")
            grades[key].append(grade)
            comparisons.append(dict(key=key, stage=stage, comparison=grade,
                                    theorems=",".join(names), internal_result=result,
                                    boundary=boundary, evidence=where,
                                    convention=entry.get("convention", "-"),
                                    historical_supplied=entry.get("supplied", "-"),
                                    historical_domain=entry.get("domain", "-")))
        for row in claims:
            key = row["key"]
            if stage in COUNTS:
                require(str(len(grades[key])) == row[stage], f"Wrong count for {stage}/{key}")
            else:
                expected = [] if row[stage] == "-" else [row[stage]]
                require(grades[key] == expected, f"Wrong comparison for {stage}/{key}")
    require(digest.hexdigest() == EVIDENCE, "Changed historical comparison evidence")
    mapped = {r["key"] for r in comparisons}
    for row in claims:
        expected = "mapped" if row["key"] in mapped else "unmapped"
        require(row["internal_comparison"] == expected, "Wrong coverage at " + row["key"])
    missing = {r["key"] for r in claims if r["category"] == "assertion"} - mapped
    require(missing == ADDITIONS.keys(), "Unexpected unmapped assertions")
    return claims, comparisons


def check_dependencies(data, proofs):
    """Demand all four cited theorems on both proof paths, excluding type-only edges."""
    required = {NS + name for _, names, _, _ in ADDITIONS.values() for name in names}
    for root in ("sphere_return", "sphere_model"):
        require(NS + root in proofs and required <= proofs, "Missing spherical proof for " + root)
        seen, todo = set(), [NS + root]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            _, _, _, deps, type_deps = data[name]
            todo.extend((set(deps) - set(type_deps)) & proofs)
        require(required <= seen, f"Missing proof dependencies of {root}: {required - seen}")


def reports():
    data, proofs, checksum = ledger(SAVED / "kernel.json.gz")
    claims, comparisons = baseline(proofs)
    check_dependencies(data, proofs)
    for row in claims:
        key = row["key"]
        status = row.pop("exact_source_status")
        mapped = row.pop("internal_comparison")
        if key in ADDITIONS:
            title, names, result, boundary = ADDITIONS[key]
            require(row["title"] == title and row["category"] == "assertion"
                    and mapped == "unmapped", "Wrong new comparison " + key)
            comparisons.append(dict(key=key, stage="spherical", comparison="partial",
                                    theorems=",".join(NS + name for name in names),
                                    internal_result=result, boundary=boundary,
                                    evidence="spherical/check_claims.py", convention="-",
                                    historical_supplied="-", historical_domain="-"))
            mapped = "mapped"
        row.update(spherical="partial" if key in ADDITIONS else "-",
                   internal_comparison=mapped, exact_source_status=status)
    assertions = {r["key"] for r in claims if r["category"] == "assertion"}
    require(len(assertions) == 198 and
            assertions <= {r["key"] for r in comparisons}, "Incomplete assertion coverage")
    require(len(comparisons) == 780, "Unexpected comparison count")
    grades = defaultdict(set)
    mentions = []
    for row in comparisons:
        grades[row["key"]].add(row["comparison"])
        mentions.extend(row["theorems"].split(","))
    summary = dict(kernel_sha256=checksum, source_archive_sha256=SOURCE,
                   prior_claims_sha256=BASELINE, prior_evidence_sha256=EVIDENCE,
                   items=len(claims), named_assertions=len(assertions),
                   mapped_named_assertions=sum(bool(grades[k]) for k in assertions),
                   named_assertion_grades=Counter(",".join(sorted(grades[k])) for k in assertions),
                   comparison_rows=len(comparisons), citations=len(mentions),
                   distinct_cited_theorems=len(set(mentions)),
                   exact_source_status=Counter(r["exact_source_status"] for r in claims),
                   new_partial_comparisons=sorted(ADDITIONS),
                   assessment="A mapping may be partial or a correction. Counted rows retain "
                              "the historical scope of their statements. No source status is transferred.")
    return {"claims.tsv": encode_table(claims), "comparisons.tsv": encode_table(comparisons),
            "claims-summary.json": (json.dumps(summary, sort_keys=True, indent=2) + "\n").encode()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Refresh the three spherical claim reports")
    args = parser.parse_args()
    for filename, output in reports().items():
        path = SAVED / filename
        if args.write:
            path.write_bytes(output)
        require(path.read_bytes() == output, "Stale claim report " + filename)
    print("Checked 780 comparisons. All 198 assertions have mappings, including partial results.")
