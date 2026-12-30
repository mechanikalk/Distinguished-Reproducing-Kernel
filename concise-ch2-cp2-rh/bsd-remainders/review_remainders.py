"""Trace the restrictions on one candidate in the replayed kernel.

Follow theorem types for statements. Follow full proof terms separately.
The graph is an index. Its edges do not determine logical implication.
"""
from pathlib import Path
import sys

from check_remainders import NS, SAVED, points

# The earlier review scripts import a module called review.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bsd-finite-support"))
from review_support import index, measurements, path


def inspect():
    rows = index(SAVED)
    scope = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    common = scope["BUIndependent"] & (scope["BOFades"] | scope["BUCoeff"])
    print("Shared RH definitions", sorted(common))
    for key in ("BUIndependent", "BUCoeff", "BOFades", "BGdPath", "BARead", "BVPick"):
        for target in ("BUError", "BUFree", "BOThin", "BOTotal", "CountRead"):
            route = path(rows, key, target)
            if route:
                print(route)
    for rank in ("BUIndependent", "BUFree"):
        both = {n for n, links in scope.items() if {rank, "BOThin"} <= links}
        first = [n for n in both if scope[n] & both == {n}]
        print(rank, "with BOThin in", len(both), "statements or definitions")
        for kind in ("definition", "theorem"):
            print("  innermost", kind, *sorted(n for n in first if rows[NS+n][1] == kind))
    targets = ("BOAgree", "BUCoeff", "BUIndependent", "BVPick", "BUAdvance", "BGdPath", "BUFree", "BOFades", "BOThin", "BUClaim",
               "BUBSD", "polar_select", "polar_closed")
    for key in ("brm_marks", "brm_detect", "brm_short", "brm_weight", "brm_absolute",
                "brm_square", "brm_result", "brm_return", "brm_model"):
        deps = points.lock.closure(rows, NS+key)
        print(key, "in the full proof", *(k for k in targets if NS+k in deps))
    if (SAVED / "marks/summary.json").exists():
        other = index(SAVED / "marks")
        for key in ("BUCount", "BUCoeff", "BUIndependent", "BUFree", "BOFades", "BUBSD"):
            if rows[NS+key] != other[NS+key]:
                raise ValueError("Changed shared declaration " + key)
        print("Both inventories have the same count, coefficient, independence, freedom, fading and target definitions.")
        for key in ("bmk_point", "bmk_cells", "bmk_count", "bmk_compare", "bmk_result"):
            deps = points.lock.closure(other, NS+key)
            print(key, "in the full proof", *(k for k in targets if NS+k in deps))
    for key in ("BUClaim", "BUBSD"):
        direct = sorted(n for n in scope if rows[NS+n][1] == "theorem" and NS+key in rows[NS+n][4])
        print("Direct mentions of", key, "in theorem statements", *direct)
        for n in direct:
            statement = " ".join(rows[NS+n][2].replace(NS, "").split())
            start = statement.index(key)
            print(" ", n, statement[start:start+48])


if __name__ == "__main__":
    inspect()
