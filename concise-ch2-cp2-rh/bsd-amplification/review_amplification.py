"""Compare the checked statement index with the actual proof dependencies."""
from pathlib import Path
import sys

from check_amplification import NS, SAVED, points

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bsd-finite-support"))
from review_support import index, path, review


def inspect(saved):
    review(saved)
    rows = index(saved)
    for initial in ("BUIndependent", "BUCoeff", "BOFades", "BAmReading", "BOrLoss"):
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
    print("Full proof dependencies including definitions")
    tests = ("BUIndependent", "BUFree", "BVList", "BUMask", "BUCoeff", "BORepeat",
             "BOrLoss", "BAmReading", "BOThin", "BOFades", "BUClaim", "BUBSD")
    for name in ("bam_gain", "bam_access", "bam_cross", "bam_pair", "bam_list",
                 "bam_reading", "bam_along", "bam_test", "bam_joint", "bam_return"):
        deps = points.lock.closure(rows, NS + name)
        print(" ", name, *(n for n in tests if NS + n in deps))


if __name__ == "__main__":
    inspect(SAVED)
