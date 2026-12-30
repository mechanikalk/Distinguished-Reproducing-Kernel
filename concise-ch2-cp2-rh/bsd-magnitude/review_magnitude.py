"""Compare the checked statement index with the actual proof dependencies."""
from pathlib import Path
import sys

from check_magnitude import NS, SAVED, points

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bsd-finite-support"))
from review_support import index, path, review, measurements


def first_meetings(rows):
    """Retain joint statements with no earlier joint dependency.

    For a definition inspect its dependencies. For a theorem inspect the type.
    The resulting names still need a check of quantifiers.
    """
    scopes = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    for rank in ("BUIndependent", "BUAdvance", "BUFree"):
        both = {n for n, scope in scopes.items() if {rank, "BOThin"} <= scope}
        first = sorted(n for n in both if not (scopes[n] - {n}) & both)
        print(rank, "and BOThin", len(both), "joint statements,", len(first), "first meetings")
        for n in first:
            print(" ", n)
            for target in (rank, "BOThin"):
                print("   ", path(rows, n, target))


def direct_targets(rows):
    for target in ("BUBSD", "BUClaim"):
        print("Direct appearances of", target, "in checked theorem types")
        for name, row in sorted(rows.items()):
            if row[1] == "theorem" and NS + target in row[4]:
                statement = " ".join(row[2].replace(NS, "").split())
                start = statement.index(target)
                print(" ", name.removeprefix(NS), statement[start:start+65])
    for phrase in ("BOThin Q e o (BUCoeff", "BOFades Q e o (BUCoeff"):
        print("Direct text matches for", phrase)
        for name, row in sorted(rows.items()):
            if row[1] == "theorem":
                statement = " ".join(row[2].replace(NS, "").split())
                start = statement.find(phrase)
                if start >= 0:
                    print(" ", name.removeprefix(NS), statement[start:start+64])


def inspect(saved):
    review(saved)
    rows = index(saved)
    for initial in ("BMagPair", "BMagCover", "BMagStage", "BSmSize", "BUIndependent", "BUCoeff", "BOFades"):
        for target in ("BUError", "BUFree", "CountRead", "BOScan", "BOTotal", "BOThin"):
            route = path(rows, initial, target)
            if route:
                print(route)
    first_meetings(rows)
    direct_targets(rows)
    print("Theorem types directly mentioning both the original coefficient and a growth test")
    for target in ("BOThin", "BOFades"):
        print(" ", target, *(name.removeprefix(NS) for name, row in sorted(rows.items())
                             if row[1] == "theorem" and {NS+"BUCoeff", NS+target} <= set(row[4])))
    print("Theorem types directly mentioning either independence or advance together with a growth test")
    for rank in ("BUIndependent", "BUAdvance", "BUFree"):
        for test in ("BOThin", "BOFades"):
            direct = [n.removeprefix(NS) for n, row in sorted(rows.items())
                      if row[1] == "theorem" and {NS+rank, NS+test} <= set(row[4])]
            print(" ", rank, test, len(direct), *direct)
    print("Full proof dependencies including definitions")
    tests = ("BUIndependent", "BUFree", "BVList", "BUMask", "BUCoeff", "BORepeat",
             "BMagPair", "BMagCover", "BSmSize", "BSzFlat", "BOThin", "BOFades", "BUClaim", "BUBSD")
    for name in ("bu_step", "biv_joint", "bgd_same", "bsim_independent", "blf_lift", "blf_test",
                 "bmag_unique", "bmag_local", "bmag_pair", "bmag_cover", "bmag_obstruction",
                 "bmag_large", "bmag_shift", "bmag_small", "bmag_signs", "bmag_together",
                 "bmag_return"):
        deps = points.lock.closure(rows, NS + name)
        print(" ", name, *(n for n in tests if NS + n in deps))


if __name__ == "__main__":
    inspect(SAVED)
