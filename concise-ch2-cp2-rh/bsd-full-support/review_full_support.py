"""Index source conjunctions and trace actual uses in the saved kernel.

The branch parser preserves scopes. Conclusions as well as premises are
indexed. Lower bounds below are search hints, never steps in a Lean proof.
"""
from collections import defaultdict
from contextlib import redirect_stdout

import check_full_support as pkg
from check_full_support import NS, SAVED, points, require
from review_signed_support import prior, matching, at_least_two, index as baseline
import itertools


def guards(expr, env):
    """Extend the earlier order scan with row equality, sums and divisors."""
    yield from prior.guards(expr, env)
    expr = prior.unwrap(expr)
    if not all(isinstance(token, str) for token in expr):
        return
    marked = tuple(env.get(token, token) for token in expr)
    if len(expr) == 4 and expr[:2] == ("SameRow", "Q"):
        yield marked[2], "same", marked
        yield marked[3], "same", marked
    if len(expr) == 5 and expr[:2] == ("IntrinsicSum", "Q"):
        yield marked[4], "sum", marked
    if len(expr) == 6 and expr[:4] == ("CountDvd", "Q", "e", "o"):
        yield marked[5], "multiple", marked
    if len(expr) == 8 and expr[:4] == ("BZcMoment", "Q", "e", "o"):
        yield marked[6], "moment", marked
    if len(expr) == 15 and expr[:4] == ("BZdCross", "Q", "e", "o"):
        yield marked[4], "signed-total", marked


# Keep the binder and branch conventions of review_conjunctions.branches.
def branches(text):
    """Yield compatible sets of source clauses. Never merge alternatives,
    the two sides of an equivalence or distinct universal instantiations.
    """
    form = prior.grouped(text)
    first = form.index(":=" if form[0] == "def" else ":")
    serial = itertools.count(1)

    def facts(expr, env, role):
        expr = prior.unwrap(expr)
        if prior.operator(expr)[0] in ("→", "↔", "∨"):
            return ()
        return tuple((slot, tag, atom, role) for clause in prior.atoms(expr)
                     for slot, tag, atom in guards(clause, env) if isinstance(slot, str))

    def walk(expr, env, seen, role):
        expr = prior.unwrap(expr)
        if not expr:
            return
        if expr[0] in ("∀", "∃") and "," in expr:
            comma = expr.index(",")
            bound = tuple(itertools.takewhile(lambda tok: tok != ":", expr[1:comma]))
            scoped = env.copy()
            for key in bound:
                if isinstance(key, str):
                    scoped[key] = key + "@" + str(next(serial))
            yield from walk(expr[comma + 1:], scoped, seen, role)
            return
        op, idx = prior.operator(expr)
        if op in ("↔", "∨"):
            yield from walk(expr[:idx], env, seen, role)
            yield from walk(expr[idx + 1:], env, seen, role)
        elif op == "→":
            condition = expr[:idx]
            if prior.operator(prior.unwrap(condition))[0] or prior.unwrap(condition)[:1] == ("∀",):
                yield from walk(condition, env, seen, "nested")
            yield from walk(expr[idx + 1:], env, seen + facts(condition, env, "if"), role)
        elif op == "∧":
            clauses = list(prior.atoms(expr))
            here = seen + tuple(f for clause in clauses for f in facts(clause, env, role))
            yield here
            for clause in clauses:
                if prior.operator(clause)[0] or clause[:1] in (("∀",), ("∃",)):
                    yield from walk(clause, env, here, role)
        else:
            yield seen + facts(expr, env, role)

    params = ()
    if form[0] == "theorem":
        for binder in form[2:first]:
            if isinstance(binder, tuple) and ":" in binder:
                premise = binder[binder.index(":") + 1:]
                if prior.operator(prior.unwrap(premise))[0] or prior.unwrap(premise)[:1] == ("∀",):
                    yield from walk(premise, {}, params, "nested")
                params += facts(premise, {}, "if")
    yield from walk(form[first + 1:], {}, params, "body")


def lower_bounds(branch):
    """Track bounds truncated at two, including equivalent representatives.

    CountDvd d n only contributes d ≤ n after n has been found positive.
    IntrinsicSum only propagates from two counts. A raw signed reading
    is not necessarily a count.
    """
    tags = defaultdict(set)
    atoms = set()
    for slot, tag, atom, _ in branch:
        tags[slot].add(tag)
        atoms.add((slot, tag, atom))
    lower = {"e": 1, "o": 0}
    changed = True
    while changed:
        changed = False

        def raise_to(k, v):
            nonlocal changed
            if min(v, 2) > lower.get(k, -1):
                lower[k] = min(v, 2)
                changed = True

        for slot, tag, atom in atoms:
            if tag in {"prime", "two", "above-one", "moment"}:
                raise_to(slot, 2)
            elif tag == "count":
                raise_to(slot, 0)
            elif tag in {"strict-above", "at-least"} and atom[4] in lower:
                raise_to(slot, lower[atom[4]] + int(tag == "strict-above"))
            elif tag == "same":
                for k in atom[2:]:
                    if k in lower:
                        raise_to(slot, lower[k])
                    if not tags[k] <= tags[slot]:
                        tags[slot].update(tags[k])
                        changed = True
            elif tag == "sum" and atom[2] in lower and atom[3] in lower:
                raise_to(slot, lower[atom[2]] + lower[atom[3]])
            elif tag == "multiple" and lower.get(slot, 0) >= 1 and atom[4] in lower:
                raise_to(slot, lower[atom[4]])
            if slot in lower and "nonzero" in tags[slot]:
                raise_to(slot, 1)
            if lower.get(slot, 0) >= 1 and "nonunit" in tags[slot]:
                raise_to(slot, 2)
    return {k for k, value in lower.items() if value >= 2}


def index(sources, named=True):
    out = defaultdict(set)
    for name, (loc, signature) in sources.items():
        for branch in branches(signature):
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
    earlier = set(baseline(sources))
    print("Earlier rules", len(earlier), "Additional declarations", *sorted(results.keys() - earlier))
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
            if labels & {"BOTotal", "next-BOTotal", "signed-total"}:
                observed.add(name)
            print(name, sources[name][0], key, *[f"{t}({r})" for t,r in tags])
    print("Explicit n equals two on some branch", len(numeric))
    print("Other branches with n at least two", len(varying))
    print("Total or signed crossing at that n in the same branch", len(observed), *sorted(observed))
    print("Expanded rank with growth or total in named n group", len(joint), *joint)
    print("Joint beyond branches fixing n to two", *sorted(varying.intersection(joint)))
    print("Joint with a total or signed crossing on that n", *sorted(observed.intersection(joint)))
    candidates = {n: src for n, src in sources.items()
                  if prior.RANK & routes[NS+n].keys()
                  and (prior.GROWTH | {"BOTotal"}) & routes[NS+n].keys()}
    for name, hits in sorted(index(candidates, named=False).items()):
        for slot, clauses in sorted(hits):
            if any(tag in {"BOTotal", "next-BOTotal", "signed-total"} for tag, _ in clauses):
                print("Joint at a total or signed crossing under any variable name", name, slot, *clauses)
    # A theorem quantified over all positive endpoints can be instantiated
    # at n ≥ 2 without spelling out that restriction. Include such sources
    # as well as ones which only quantify a particular witness or interval.
    wider = set()
    for name, (loc, signature) in candidates.items():
        for branch in branches(signature):
            restricted = lower_bounds(branch)
            for slot, tag, atom, role in branch:
                if tag in {"signed-total", "BOTotal", "next-BOTotal"} and slot not in restricted:
                    wider.add(name)
    print("Further joint statements with an endpoint without this lower bound",
          len(wider), *sorted(wider))
    for name in sorted(wider):
        print("Wider statement", name, *sources[name])
    for name in joint + ["BEnResult", "BEnSmall", "BEnAtDepth", "BGbCheck", "BExJoint", "BCnSample"]:
        print("Inspect joint statement", *sources[name])
    for tag in ("BBMiddle", "BBLayer", "BBGrowth", "BBNegligible", "BCrSmall"):
        uses = sorted(n.removeprefix(NS) for n, row in rows.items()
                      if NS+tag in row[3 if row[1] == "definition" else 4])
        print("Direct statement uses", tag, len(uses), *uses)
        if tag == "BBMiddle":
            for key in [tag, *uses]:
                print("Middle test", key, *sources[key])
    both, direct = matching(rows, sources)
    if path == SAVED:
        require("BZeJoint" in both - direct, "Check new joint statement")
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
        for name in ["bze_all", "bze_power", "bze_uniform", "bze_many", "bze_pair", "bze_large"]:
            require(not ({"BOThin","BOFades","BUIndependent"} & routes[NS+name].keys()),
                    "Check extra hypothesis in "+name)
        for name in [n for n in pkg.STATEMENTS if n.startswith("BZe")]:
            print("Checked source", *sources[name])


if __name__ == "__main__":
    for path, filename in [(pkg.supplier.SAVED,"prior-conjunctions.txt"), (SAVED,"conjunctions.txt")]:
        with (SAVED / filename).open("w") as out, redirect_stdout(out):
            prior.inspect(path, full=True)
        review(path)
