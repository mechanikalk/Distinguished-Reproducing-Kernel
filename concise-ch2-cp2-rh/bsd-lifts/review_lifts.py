"""Compare the checked statement index with the actual proof dependencies."""
from pathlib import Path
import sys

from check_lifts import NS, SAVED, points

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bsd-finite-support"))
from review_support import index, path, review


def inspect(saved):
    review(saved)
    rows = index(saved)
    for initial in ("BLfPart", "BLfMiddle", "BSimRange", "BOrLoss", "BUIndependent", "BUCoeff", "BOFades"):
        for target in ("BUError", "BUFree", "CountRead", "BGdJump", "BOTotal", "BOThin"):
            route = path(rows, initial, target)
            if route:
                print(route)
    print("Direct appearances of BUBSD in checked theorem types")
    for name, row in sorted(rows.items()):
        if row[1] == "theorem" and NS + "BUBSD" in row[4]:
            statement = " ".join(row[2].replace(NS, "").split())
            start = statement.index("BUBSD")
            print(" ", name.removeprefix(NS), statement[start:start+52])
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
             "BOrLoss", "BSimRange", "BLfMiddle", "BOThin", "BOFades", "BUClaim", "BUBSD")
    for name in ("biv_joint", "bgd_same", "bsim_independent", "bsim_supply", "bsim_total",
                 "blf_inside", "blf_lift", "blf_escape", "blf_joint", "blf_test",
                 "blf_edges", "blf_cut", "blf_trim", "blf_return"):
        deps = points.lock.closure(rows, NS + name)
        print(" ", name, *(n for n in tests if NS + n in deps))


if __name__ == "__main__":
    inspect(SAVED)
