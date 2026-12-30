"""Inspect joint theorem types separately from the proofs that use them."""
from check_oblong import NS, SAVED, points
from review_long import index, review, direct_targets, first_meetings, path


def inspect():
    review(SAVED)
    rows = index(SAVED)
    first_meetings(rows)
    direct_targets(rows)
    for start in ("BUIndependent", "BUCoeff", "BOFades", "BObEdge", "BObSmall"):
        for target in ("BUError", "BUFree", "BODiv", "BOScan", "BOTotal", "BOThin"):
            route = path(rows, start, target)
            if route:
                print(route)
    print("Dependencies of each proof, including definition bodies")
    names = ("BUChain", "BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BORepeat",
             "BObRead", "BObEdge", "BObMatch", "BObSmall", "BCnAverage", "BOThin",
             "BOFades", "BUClaim", "BUBSD")
    for name in ("bu_step", "biv_joint", "bgd_rank", "broot_each", "blong_pair", "bmag_small",
                 "bob_unique", "bob_balance", "bob_exact", "bob_depth", "bob_head", "bob_rank",
                 "bob_small", "bob_fades", "bob_claim", "bob_return"):
        closure = points.lock.closure(rows, NS + name)
        print(" ", name, *(n for n in names if NS + n in closure))
    print("Theorems directly mentioning both a rank and a growth predicate")
    for rank in ("BUIndependent", "BUFree", "BUAdvance"):
        for test in ("BOThin", "BOFades", "BObSmall"):
            direct = [n.removeprefix(NS) for n, row in sorted(rows.items())
                      if row[1] == "theorem" and {NS+rank, NS+test} <= set(row[4])]
            print(" ", rank, test, len(direct), *direct)


if __name__ == "__main__":
    inspect()
