"""Index source conjunctions and trace actual uses in the saved kernel.

The branch parser preserves scopes. Conclusions as well as premises are
indexed. Lower bounds below are search hints, never steps in a Lean proof.
"""
from collections import defaultdict
from contextlib import redirect_stdout

import check_signed_support as pkg
from check_signed_support import NS, SAVED, points, require
from review_polynomial_support import prior, matching, at_least_two


def lower_bounds(branch):
    """Propagate only zero, one and two as lower bounds on the same branch.

    A source unit or a prime supplies a bound immediately. A positive count
    supplies one, a nonunit positive count supplies two. Propagate across
    weak and strict inequalities and successors. A disjunction in a premise
    cannot contribute both alternatives.
    """
    tags = defaultdict(set)
    for slot, tag, _, _ in branch:
        tags[slot].add(tag)
    lower = {"e": 1, "o": 0}
    for key, found in tags.items():
        if found & {"prime", "two", "above-one"} or {"count","nonzero","nonunit"} <= found:
            lower[key] = 2
        elif "count" in found:
            lower[key] = max(lower.get(key, 0), int("nonzero" in found))
    edges = []
    for dest, tag, atom, _ in branch:
        if tag in {"strict-above", "at-least"}:
            edges.append((atom[4], dest, int(tag == "strict-above")))
        elif tag == "predecessor":
            edges.append((atom[2], dest, 1))
    changed = True
    while changed:
        changed = False
        for src, dest, increment in edges:
            if src not in lower:
                continue
            candidate = min(2, lower[src] + increment)
            if candidate > lower.get(dest, -1):
                lower[dest] = candidate
                changed = True
    return {key for key, bound in lower.items() if bound >= 2}


def index(sources, named=True):
    out = defaultdict(set)
    for name, (loc, signature) in sources.items():
        for branch in prior.branches(signature):
            for key in lower_bounds(branch):
                if named and key.partition("@")[0] != "n":
                    continue
                clauses = tuple(sorted({(tag, role) for slot, tag, _, role in branch if slot == key}))
                out[name].add((key, clauses))
    return out


def review(path):
    rows, records, sources = prior.inventory(path)
    prior.audit_scopes()
    _, routes = prior.traces(rows)
    print("Review", path.name, len(sources), "matched BSD declarations")
    for group, hits in sorted(at_least_two(sources).items()):
        print(group, len({name for name, *_ in hits}))
    results = index(sources)
    print("Named n with a lower bound of two", len(results))
    joint = []
    numeric = set()
    varying = set()
    observed = set()
    for name in sorted(results):
        hits = routes[NS + name].keys()
        if prior.RANK & hits and (prior.GROWTH | {"BOTotal"}) & hits:
            joint.append(name)
        for key, tags in sorted(results[name]):
            labels = {tag for tag, _ in tags}
            (numeric if "two" in labels else varying).add(name)
            if "BOTotal" in labels or "next-BOTotal" in labels:
                observed.add(name)
            print(name, sources[name][0], key, *[f"{t}({r})" for t,r in tags])
    print("Explicit n equals two on some branch", len(numeric))
    print("Other branches with n at least two", len(varying))
    print("Total at that n directly in the same branch", len(observed), *sorted(observed))
    print("Expanded rank with growth or total in named n group", len(joint), *joint)
    print("Joint beyond branches fixing n to two", *sorted(varying.intersection(joint)))
    print("Joint with a direct total on that n", *sorted(observed.intersection(joint)))
    candidates = {n: src for n, src in sources.items()
                  if prior.RANK & routes[NS+n].keys()
                  and (prior.GROWTH | {"BOTotal"}) & routes[NS+n].keys()}
    for name, hits in sorted(index(candidates, named=False).items()):
        for slot, clauses in sorted(hits):
            if any(tag in {"BOTotal", "next-BOTotal"} for tag, _ in clauses):
                print("Joint at a direct total under any variable name", name, slot, *clauses)
    for name in joint + ["BEnResult", "BEnSmall", "BEnAtDepth", "BGbCheck", "BExJoint", "BCnSample"]:
        print("Inspect joint statement", *sources[name])
    both, direct = matching(rows, sources)
    if path == SAVED:
        require("BZdJoint" in both - direct, "Check new joint statement")
        require({"BZdCore", "bzd_cross", "bzd_change", "bzd_middle", "BZcMoment"} <= results.keys(),
                "Missing nonunit cases")
        points.lock.validate(rows, records, [pkg.CORE_ENTRY, pkg.ENTRY])
        for name, deps in pkg.DIRECT.items():
            root = NS + name
            row = rows[root]
            require({pkg.qualified(n) for n in deps} <= set(row[3]), "Changed branch " + name)
            print("Inputs", name, *[b[0] for b in records[root] if b[1]])
            print("Proof references", name, *sorted(k.removeprefix(NS) for k in set(row[3])-set(row[4])
                                                  if k.startswith(NS)))
        for name in ["bzd_cross", "bzd_square", "bzd_pair", "bzd_length", "bzd_large"]:
            require(not ({"BOThin","BOFades","BUIndependent"} & routes[NS+name].keys()),
                    "Check extra hypothesis in "+name)
        for name in ["BZdFirst","BZdMiddle","BZdLoss","BZdCross","BZdLarge","BZdQuiet",
                     "BZdSquare","BZdCells","BZdPair","BZdCore","BZdJoint"]:
            print("Checked source", *sources[name])


if __name__ == "__main__":
    for path, filename in [(pkg.supplier.SAVED,"prior-conjunctions.txt"), (SAVED,"conjunctions.txt")]:
        with (SAVED / filename).open("w") as out, redirect_stdout(out):
            prior.inspect(path, full=True)
        review(path)
