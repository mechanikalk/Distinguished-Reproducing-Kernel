"""Locate the common reading and joint tests in the checked source inventory.

Follow definition bodies and the types of theorems. Neither the number of
occurrences nor the existence of a path proves any direction of implication.
No Lean source imports this index.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bsd-prime-signs"))
from review_signs import index, measurements, path, NS, SAVED as ORIGINAL


def review(saved):
    rows = index(saved)
    scope = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    common = scope["BUIndependent"] & (scope["BUCoeff"] | scope["BOFades"])
    print(saved.name, "shared RH definitions", sorted(common))
    for name in ("BUIndependent", "BUCoeff", "BOFades", "BGdTest", "BExChecks",
                 "bfs_order", "bfs_rank", "bfs_uniform"):
        if name in scope:
            for target in ("BUError", "BUFree", "BOThin", "BOTotal"):
                route = path(rows, name, target)
                if route:
                    print(route)
    for rank in ("BUIndependent", "BUFree"):
        joint = {n for n, deps in scope.items() if {rank, "BOThin"} <= deps}
        # Remove wrappers that lead to a different joint declaration.
        first = sorted(n for n in joint if (scope[n] & joint) == {n})
        print(rank, "and BOThin,", len(joint), "joint statements or definitions")
        for kind in ("definition", "theorem"):
            print("  innermost", kind, *(n for n in first if rows[NS+n][1] == kind))
    for label in ("BUClaim", "BUBSD"):
        direct = [n for n in scope if rows[NS+n][1] == "theorem"
                  and NS+label in rows[NS+n][4]]
        print("  theorem types directly mentioning", label, *sorted(direct))


if __name__ == "__main__":
    review(ORIGINAL)
    current = ORIGINAL.parent / "bsd-finite-support"
    if (current / "summary.json").exists():
        review(current)
