"""Write a workspace index separately from the checked kernel inventory."""
from collections import defaultdict
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
NAMES = """
BZeCost BZeUniform BZePower BZeMany BZeQuiet BZeLarge BZeCore BZeAt BZePair BZeMarked BZeJoint
bze_all bze_uniform bze_power bze_many bze_joint bze_large BZdFirst BZdMiddle BZdCross BZdLoss BZdPair BZdQuiet BZdCore BZcMoment BZcTest BZcChange
bzd_search bzd_length bzd_cross bzd_large bzd_square bzd_test bzd_joint bsr_match
byp_peak BYnJoint BUlCommon BYmMarks BUBSD BUClaim BUStep BUIndependent BOThin
BOFades BUAdvance BBGrowth BBMiddle BBNegligible BLWeight BBLayer bl_cut BBRate
BInPass BInWeights BSpAvoid BYyHit BYyChecks BZdJoint BZdLarge BZdSquare BZdCells
""".split()


def search():
    word = re.compile(r"\b(" + "|".join(NAMES) + r")\b")
    hits = defaultdict(list)
    files = 0
    for file in sorted(ROOT.glob("**/*.lean")):
        path = file.relative_to(ROOT)
        if any(t.startswith(".") for t in path.parts):
            continue
        files += 1
        for line, source in enumerate(file.read_text().splitlines(), 1):
            for key in sorted(set(word.findall(source))):
                hits[key].append((path, line, source.strip()))
    with (ROOT / "verification/bsd-full-support/search.txt").open("w") as out:
        print(files, "non-hidden Lean sources searched", file=out)
        for name in NAMES:
            rows = hits[name]
            count = len({r[0] for r in rows})
            print(name, len(rows), "lines in", count, "non-hidden Lean files", file=out)
            for path, line, source in rows:
                print(f"{path}#L{line}", source, file=out)
            print(name, len(rows), count)


if __name__ == "__main__":
    search()
