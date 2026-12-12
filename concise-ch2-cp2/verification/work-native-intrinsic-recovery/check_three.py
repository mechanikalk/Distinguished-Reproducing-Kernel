"""Check the finite implications used in Three.full, including all omissions."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import sys
from check_ledger import HERE, N, block, parse, require


def inventory():
    src = {k: (HERE / f"NativeLocal{k}.lean").read_bytes()
           for k in ("Table", "Queries", "Meaning", "Direct")}
    table, _, _ = parse(src)
    direct = src["Direct"].decode()
    require(block(direct, "def Restore (V : Interpretation) (n : Nat) :=") ==
            "V n → ∃ xs, n ∉ xs ∧ Holds V xs ∧ LocalCheck.check rules (xs,[n]) [n]=true",
            "Restore changed")
    require(block(direct, "def Three (Q : X → X → Prop) (e f i : X) :=") ==
            "let V := meaning Q e f i Restore V 15 ∧ Restore V 1 ∧ Restore V 14",
            "Three changed")
    checks = (15, 1, 14)
    choices = [part for size in range(4) for part in combinations(checks, size)]
    required = {n: sum(1 << x for x in table[n][0]) for n in checks}
    raw, filtered = Counter(), Counter()
    # These implications are Lean consequences or projections of the
    # meanings. They are narrower than arbitrary forward rule closure.
    implications = [
        ([16], [1, 9, 10, 12, 13, 14]),  # PointGround and PointGround.integers
        ([1, 2, 3, 4, 5], [15]),         # PencilMoves.fork
        ([1, 2, 3, 4, 5, 6], [8]),       # PencilMoves.full_rays
        ([7, 13], [11]),                 # sparse tests plus point limits
    ]
    def mask(xs):
        return sum(1 << x for x in xs)

    rules = [(mask(a), mask(b)) for a, b in implications]
    for v in range(1 << N):
        ok = tuple(i for i in checks if not v & (1 << i) or v & required[i] == required[i])
        raw[ok] += 1
        # A rectangle gives a fork. Address 14 means no rectangle.
        if v & mask([14, 15]) and all(v & a != a or v & b == b for a, b in rules):
            filtered[ok] += 1
            if ok == checks:
                require(v == (1 << N) - 1, "Partial assignment survives all checks")
    counts = []
    for part in choices:
        def total(c):
            return sum(n for ok, n in c.items() if set(part) <= set(ok))
        counts.append(dict(repairs=list(part), raw=total(raw), with_implications=total(filtered)))
    require(counts[-1]["with_implications"] == 1 and counts[-1]["raw"] > 1, "Full assignment")
    require(all(c["with_implications"] > 1 for c in counts[:-1]), "Omissions")
    return dict(source_sha256={k: sha256(v).hexdigest() for k, v in src.items()},
                scope="Boolean projections only. Lean supplies geometric witnesses for each omission.",
                semantic_disjunction=[14, 15], implications=[list(rule) for rule in implications], counts=counts)


if __name__ == "__main__":
    data = inventory()
    dest = HERE / "three.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, indent=2)
            out.write("\n")
    require(json.loads(dest.read_text()) == data, "three.json differs from the inventory")
    print("PASS  All eight subsets of the three repairs", data["counts"])
