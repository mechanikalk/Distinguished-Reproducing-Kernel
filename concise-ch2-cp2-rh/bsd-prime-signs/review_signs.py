"""Read the two tests through definition bodies and theorem types only.

A path is a reading aid. It does not tell which way an implication runs.
This tool supplies no data to any Lean file or verification step.
"""
from collections import Counter, deque
from pathlib import Path
import sys

from check_signs import NS, SAVED, supplier

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bsd-windows"))
from review import index, measurements


def path(rows, start, goal):
    queue = deque([[NS + start]])
    seen = set()
    while queue:
        route = queue.popleft()
        name = route[-1]
        if name in seen:
            continue
        if name == NS + goal:
            return " → ".join(n.removeprefix(NS) for n in route)
        seen.add(name)
        row = rows[name]
        for dep in sorted(row[3 if row[1] == "definition" else 4]):
            if dep.startswith(NS) and dep not in seen:
                queue.append([*route, dep])
    return ""


def review(saved):
    rows = index(saved)
    print(saved.name, len(rows), "declarations")
    joint = Counter()
    for name, row in rows.items():
        if not name.startswith(NS):
            continue
        scope = measurements(rows, name)
        if scope & {"BUIndependent", "BUAdvance"} and scope & {"BOFades", "BOThin"}:
            joint[row[1]] += 1
    print("Both measurements reached", dict(joint))
    for target, params in (("BUClaim", "Q e o A B h"), ("BUBSD", "Q e o")):
        left, other = [], []
        for name, row in sorted(rows.items()):
            if row[1] == "theorem" and NS + target in row[4]:
                text = " ".join(row[2].replace(NS, "").split())
                group = left if f"({target} {params} ↔" in text else other
                group.append(name.removeprefix(NS))
        print(target, "directly on the left of ↔ in", len(left), *left)
        print("Other direct mentions in theorem types", len(other), *other)
    for start in ("BUIndependent", "BOFades", "BGdTest", "BSgRealize", "BExChecks",
                  "BSpColumn", "BViRead", "bnp_balance", "bnp_tail", "bnp_link"):
        if NS + start not in rows:
            continue
        routes = [path(rows, start, target) for target in
                  ("BUFree", "BUSpan", "BOThin", "BOTotal", "BAUnbounded")]
        print(" | ".join(filter(bool, routes)) or f"{start} reaches none of the five readings")


if __name__ == "__main__":
    review(supplier.SAVED)
    if (SAVED / "summary.json").exists():
        review(SAVED)
