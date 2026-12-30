"""Find declarations whose statements reach both internal BSD measurements.

This is a reading index, not a decision procedure for provability. Follow
definitions used by a type, without counting mentions in a theorem proof.
"""
from collections import Counter
import gzip
import json

from check_windows import NS, SAVED, sha, supplier


def index(saved):
    raw = gzip.decompress((saved / "kernel.json.gz").read_bytes())
    if sha(raw) != json.loads((saved / "summary.json").read_text())["kernel_sha256"]:
        raise ValueError("Kernel differs from inventory")
    rows, *_ = json.loads(raw)
    return {row[0]: row for row in rows}


def measurements(rows, name):
    todo, seen = [name], set()
    while todo:
        current = todo.pop()
        if current in seen:
            continue
        seen.add(current)
        row = rows[current]
        todo.extend(row[3 if row[1] == "definition" else 4])
    return {n[len(NS):] for n in seen if n.startswith(NS)}


def report(saved):
    rows = index(saved)
    joint = []
    for name in sorted(rows):
        if not name.startswith(NS):
            continue
        scope = measurements(rows, name)
        if scope & {"BUIndependent", "BUAdvance"} and scope & {"BOFades", "BOThin"}:
            joint.append(name)
    print(saved.name, len(rows), "declarations")
    print("Both tests in the statement or its definitions", len(joint),
          dict(Counter(rows[name][1] for name in joint)))
    for target in ("BUClaim", "BUBSD"):
        names = [name for name, row in rows.items()
                 if row[1] == "theorem" and NS + target in row[4]]
        print(target, "directly in", len(names), "theorem types")
        for name in sorted(names):
            print(" ", name.removeprefix(NS), " ".join(rows[name][2].replace(NS, "").split()))
    print("Declarations to inspect")
    print(" ".join(name[len(NS):] for name in joint))


if __name__ == "__main__":
    report(supplier.SAVED)
    if (SAVED / "summary.json").exists():
        report(SAVED)
