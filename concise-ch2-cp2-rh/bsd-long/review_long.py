"""Compare the checked statement index with the actual proof dependencies."""
from pathlib import Path
import sys

from check_long import NS, SAVED, points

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
    for initial in ("BLongAt", "BLongError", "BLongShort", "BLongTail", "BVPick", "BUIndependent", "BUCoeff", "BOFades"):
        for target in ("BUError", "BUFree", "BUIndependent", "CountRead", "BOScan", "BOTotal", "BOThin"):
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
             "BLongAt", "BLongError", "BLongShort", "BLongTail", "BCnAverage", "BOThin", "BOFades", "BUClaim", "BUBSD")
    checked = ("bu_step", "biv_joint", "bgd_same", "bsim_independent", "blf_lift", "blf_test",
                 "bmag_small", "blong_delta", "blong_gap", "blong_length", "blong_rank",
                 "blong_common", "blong_tail", "blong_pair", "blong_small", "blong_joint",
                 "blong_result")
    if NS + "broot_return" in rows:
        checked += ("broot_stop", "broot_pair", "broot_each", "broot_return")
    else:
        checked += ("blong_return",)
    for name in checked:
        deps = points.lock.closure(rows, NS + name)
        print(" ", name, *(n for n in tests if NS + n in deps))


if __name__ == "__main__":
    if sys.argv[1:] == ["selection"]:
        inspect(SAVED / "selection")
    elif not sys.argv[1:]:
        inspect(SAVED)
    else:
        raise SystemExit("usage: review_long.py [selection]")
