"""Review endpoint restrictions using the saved kernel and its hashed sources.

Run from the compact-dual root. The source pass indexes candidate statements.
The proof pass inspects actual references, with proof dependencies kept separate
from mentions in a type. Neither pass is a completeness test for provability.
"""
from collections import defaultdict
from contextlib import redirect_stdout
import re

import check_polynomial_support as pkg
from check_polynomial_support import NS, SAVED, points, require
import review_conjunctions as prior


def at_least_two(sources):
    """Recognize positive predecessor and direct lower bounds in each clause."""
    seen = defaultdict(set)
    for name, (loc, source) in sources.items():
        for branch in prior.branches(source):
            facts = defaultdict(set)
            for slot, tag, _, _ in branch:
                facts[slot].add(tag)
            for slot, tag, atom, role in branch:
                tags = facts[slot]
                if tag == "nonunit" and {"count", "nonzero"} <= tags:
                    seen["nonunit positive count"].add((name, slot, role))
                if tag == "above-one":
                    seen["strictly above one"].add((name, slot, role))
                if tag == "at-least" and "two" in facts[atom[4]]:
                    seen["at least two"].add((name, slot, role))
                if tag == "predecessor" and {"count", "nonzero"} <= facts[atom[2]]:
                    seen["positive predecessor"].add((name, slot, role))
    return seen


def matching(rows, sources):
    """Keep the two sides of an equivalence together on the same named A,B,h,i."""
    both, direct = set(), set()
    for name, (_, source) in sources.items():
        for axis, depth in re.findall(r"BUIndependent Q e o (A|o) B (\w+)\b", source):
            left = f"BUIndependent Q e o {axis} B {depth}"
            right = f"BOFades Q e o (BUCoeff Q e o {axis} B h) {depth}"
            if re.search(re.escape(right)+r"\b", source):
                both.add(name)
            if left + " ↔ " + right in source or right + " ↔ " + left in source:
                direct.add(name)
    print("Literal same-depth mentions", len(both), *sorted(both))
    print("Literal direct equivalences", len(direct), *sorted(direct))
    require("BUClaim" in direct, "Missing target")
    for target in ("BUBSD", "BUClaim", "BUStep", "BUAdvance", "BZcTest", "BZcMoment", "BZcJoint"):
        used = [key for key, row in rows.items() if NS+target in row[3 if row[1]=="definition" else 4]]
        print("Direct type references", target, len(used))
        for key in sorted(used):
            name = key.removeprefix(NS)
            if name in sources:
                loc, source = sources[name]
                if target == "BUBSD":
                    require(source.count("BUBSD Q e o ↔") == source.count("BUBSD") > 0,
                            "Check a new BUBSD reference in "+name)
                if target == "BUStep":
                    require("BUClaim" in source or "BUBSD" in source, "Check a new step in "+name)
                print(" ", target, loc, source)
            else:
                print(" ", target, key)
    return both, direct


def review(saved):
    rows, records, sources = prior.inventory(saved)
    print("Review", saved.name)
    prior.audit_scopes()
    groups = at_least_two(sources)
    _, paths = prior.traces(rows)
    for group, matches in sorted(groups.items()):
        names = {name for name, _, _ in matches}
        print("Endpoint group", group, len(names), "declarations")
        rank = {name for name in names if paths[NS+name].keys() & prior.RANK}
        total = {name for name in names if "BOTotal" in paths[NS+name]}
        fade = {name for name in names if "BOFades" in paths[NS+name]}
        print("  Rank and total", *sorted(rank & total))
        print("  Rank without total", *sorted(rank-total))
        print("  Fading", *sorted(fade))
        for name, slot, role in sorted(matches):
            print(" ", name, slot, role, sources[name][0])
    both, direct = matching(rows, sources)
    if saved == SAVED:
        require("BZcJoint" in both - direct, "New joint claim has changed shape")
        require(("BZcMoment", "n", "body") in groups["nonunit positive count"],
                "Missing the positive nonunit conjunction")
        for key in (pkg.CORE_ENTRY, pkg.ENTRY):
            points.lock.validate(rows, records, [key])
        for name in sorted(pkg.DIRECT):
            row = rows[NS+name]
            require({pkg.qualified(n) for n in pkg.DIRECT[name]} <= set(row[3]),
                    "Changed direct suppliers for "+name)
            binder = [b[0] for b in records[NS+name] if b[1]]
            print("Inputs", name, *binder)
            print("Uses", name, *sorted(k.removeprefix(NS) for k in set(row[3])-set(row[4])
                                       if k.startswith(NS)))
        for name in ("bzc_compare", "bzc_failure"):
            refs = paths[NS+name]
            require(not ({"BOThin","BOFades","BUIndependent"} & refs.keys()),
                    "Unexpected premise or conclusion "+name)
        for name in ("BZcMoment", "BZcUniform", "BZcTest", "BZcFailure", "BZcEdge", "BZcCore", "BZcJoint"):
            print("Verified source", *sources[name])
    for name in ("BYmMarks", "BPyResult", "BUlCommon", "BSpTest", "bsr_match", "brc_fixed",
                 "BYnJoint", "byp_peak", "BUClaim", "BUStep"):
        print("Selected clause", *sources[name])
    return groups


if __name__ == "__main__":
    for path, filename in [(pkg.supplier.SAVED,"prior-conjunctions.txt"), (SAVED,"conjunctions.txt")]:
        with (SAVED / filename).open("w") as out, redirect_stdout(out):
            prior.inspect(path, full=True)
        review(path)
