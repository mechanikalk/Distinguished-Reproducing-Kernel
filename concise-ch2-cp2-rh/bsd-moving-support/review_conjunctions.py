"""Inspect simultaneous BSD restrictions in the saved Lean declarations.

Run with Python -B. The default uses the moving-support replay if present,
otherwise the four-column replay. --full also prints every expanded path and
the sources of the nonunit tests. No build, replay or file writes.

Kernel paths follow theorem types and definition bodies, never proof terms.
The source scan is a scoped index of common spellings in these declarations.
It preserves branches and local binders but is not a Lean elaborator.
"""
import argparse
from collections import Counter, defaultdict, deque
import gzip
import itertools
import json
import re

from check_moving_support import NS, SAVED, require, sha, supplier
from review_moving_support import read_sources


RANK = {"BUIndependent", "BUAdvance", "BUFree"}
GROWTH = {"BOThin", "BOFades", "BBGrowth", "BBMiddle", "BBNegligible"}
# A mention of a total is a broader test than a growth hypothesis.
TARGETS = RANK | GROWTH | {"BOTotal"}
EXPAND = (
    "BUClaim", "BUStep", "BOThin", "BOFades", "BBLayer", "bb_layer",
    "BBGrowth", "bb_growth", "bb_marks", "bb_lower", "BLWeight", "BLIndex",
    "BLAt", "BLRest", "bl_cut", "BBNegligible", "BBMiddle", "bb_middle",
    "bb_middle_after", "BCrSmall", "bcv_first", "byk_first",
)


def inventory(saved):
    summary = json.loads((saved / "summary.json").read_text())
    raw = gzip.decompress((saved / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary["kernel_sha256"], "Kernel differs from " + str(saved))
    table, arguments, *_ = json.loads(raw)
    rows = {row[0]: row for row in table}
    records = {row[0]: row[1] for row in arguments}
    require(len(rows) == len(table) and len(records) == len(arguments), "Duplicate kernel records")
    sources = {}
    for kind, name, loc, signature in read_sources(summary["sources"]):
        if NS + name not in rows:
            continue  # superseded wrappers are present in the source manifest
        require(name not in sources, "Duplicate source name " + name)
        require(rows[NS + name][1] == ("definition" if kind == "def" else "theorem"),
                "Different kind for " + name)
        sources[name] = (loc, " ".join(signature.split()))
    require(set(EXPAND) <= sources.keys(), "Missing source for the block comparison")
    return rows, records, sources


def duplicates(rows, sources):
    """Compare printed theorem types and definition texts independently."""
    groups = defaultdict(list)
    for name, (_, text) in sources.items():
        kind, printed = rows[NS+name][1:3]
        key = " ".join(printed.split()) if kind == "theorem" else text.split(" ", 2)[2]
        groups[kind, key].append(name)
    print("No duplicate source or kernel names. Identical signatures are retained under each name.")
    for kind in ("theorem", "definition"):
        hits = sorted(sorted(ns) for (k, _), ns in groups.items() if k == kind and len(ns) > 1)
        print("Duplicate", kind, "groups", len(hits))
        for names in hits:
            print("Identical", kind, *names)
    print("BCrSmall tests one scan. BOThin tests BOTotal, the second running sum.")


def traces(rows):
    """One shortest type/definition path per measurement, including aliases."""
    parents = defaultdict(set)
    refs = {}
    for name, row in rows.items():
        refs[name] = set(row[3] if row[1] == "definition" else row[4])
        for dep in refs[name]:
            parents[dep].add(name)
    paths = defaultdict(dict)
    for label in sorted(TARGETS):
        target = NS + label
        require(target in rows, "Missing measurement " + label)
        paths[target][label] = (label,)
        todo = deque([target])
        while todo:
            dep = todo.popleft()
            for parent in sorted(parents[dep]):
                if label not in paths[parent]:
                    paths[parent][label] = (parent.removeprefix(NS), *paths[dep][label])
                    todo.append(parent)
    return refs, paths


def joint(rows, records, sources, full):
    refs, paths = traces(rows)
    rank = {n for n, hits in paths.items() if RANK & hits.keys()}
    window = {n for n in rank if GROWTH & paths[n].keys()}
    with_total = {n for n in rank if "BOTotal" in paths[n]}
    require(all(n.startswith(NS) and n[len(NS):] in sources for n in window | with_total),
            "A joint statement has no BSD source. Check the source inventory.")
    print("Kernel declarations", len(rows), "BSD sources", len(sources))
    print("Expanded rank and growth", len(window), "rank and total", len(with_total))
    print("A type path stops at the first occurrence of each named test.")
    frontier = set()
    for growth in sorted(GROWTH | {"BOTotal"}):
        related = {n for n in rank if growth in paths[n]}
        local = {n for n in related if not (refs[n] & related)}
        print("Joint", growth, len(related), "innermost", len(local),
              *sorted(n.removeprefix(NS) for n in local))
        frontier.update(local)
    for n in sorted(window | with_total):
        name = n.removeprefix(NS)
        if n not in frontier and not full:
            continue
        print("Paths", name, sources[name][0])
        for label, route in sorted(paths[n].items()):
            print(" ", label, " / ".join(route))
        if rows[n][1] == "theorem":
            for binder, explicit, _, terms in records[n]:
                found = set().union(*(paths.get(dep, {}).keys() for dep in terms))
                if found:
                    print(" ", "explicit" if explicit else "implicit", binder, *sorted(found))
    return window, with_total


# Parentheses and braces shield their nested connectives. A fresh suffix
# distinguishes two quantified counts even when both are printed as n.
TOKEN = re.compile(r"[\w'₀-₉]+|:=|=>|[^\s]")
OPEN = {"(": ")", "{": "}", "⦃": "⦄", "[": "]"}


def grouped(text):
    stack = [([], None)]
    for token in TOKEN.findall(text):
        if token in OPEN:
            stack.append(([], OPEN[token]))
        elif token in OPEN.values():
            group, close = stack.pop()
            require(token == close, "Unbalanced source " + text[:75])
            stack[-1][0].append(tuple(group))
        else:
            stack[-1][0].append(token)
    require(len(stack) == 1, "Unclosed source " + text[:75])
    return tuple(stack[0][0])


def unwrap(expr):
    while len(expr) == 1 and isinstance(expr[0], tuple):
        expr = expr[0]
    return expr


def atoms(expr):
    """Split conjunctions without lifting terms out of a nested implication."""
    expr = unwrap(expr)
    op, i = operator(expr)
    if op == "∧":
        yield from atoms(expr[:i])
        yield from atoms(expr[i + 1:])
    else:
        yield expr


def operator(expr):
    found = {}
    for i, tok in enumerate(expr):
        if tok in ("∀", "∃", "fun"):
            break
        if tok in ("→", "↔", "∨", "∧"):
            found.setdefault(tok, i)
    for op in ("→", "↔", "∨", "∧"):
        if op in found:
            return op, found[op]
    return "", -1


def guards(expr, names):
    """Return endpoint, restriction and full atom with all outer names marked."""
    expr = unwrap(expr)
    def renamed(t):
        if isinstance(t, tuple):
            return tuple(renamed(v) for v in t)
        return names.get(t, t)
    marked = renamed(expr)
    if len(expr) == 5 and expr[:3] == ("¬", "SameRow", "Q"):
        for unit, label in (("e", "nonunit"), ("o", "nonzero")):
            if expr[4] == unit:
                yield marked[3], label, marked
            elif expr[3] == unit:
                yield marked[4], label, marked
        return
    if expr[:4] == ("IntrinsicSum", "Q", "e", "e") and len(expr) == 5:
        yield marked[4], "two", marked
    if len(expr) == 5 and expr[:2] == ("IntrinsicSum", "Q") and expr[3] == "e":
        yield marked[4], "predecessor", marked
    if expr[:1] == ("∀",):
        # Keep this universal exclusion as one premise. Its internal
        # implications are not individual facts on the outer count.
        match = re.fullmatch(r"∀ (\w+) , CountPrime Q e o \1 → CountDvd Q e o \1 (\w+) "
                             r"→ ¬ CountDvd Q e o \1 (\w+)", " ".join(map(str, expr)))
        if match and match[1] != match[2]:
            yield names.get(match[2], match[2]), "prime-exclusion", marked
        return
    if len(expr) == 6 and expr[:5] == ("¬", "CountPrime", "Q", "e", "o"):
        yield marked[5], "nonprime", marked
    if expr[1:4] != ("Q", "e", "o"):
        return
    head = expr[0]
    if len(expr) == 5 and head in ("rc_count", "CountPrime"):
        yield marked[4], "count" if head == "rc_count" else "prime", marked
    if len(expr) == 6 and head in ("Within", "Smaller"):
        label = "strict-above" if head == "Smaller" else "at-least"
        yield marked[5], ("above-one" if expr[4] == "e" and head == "Smaller" else label), marked
    if head == "am_mul" and len(expr) == 7 and expr[4] == expr[5]:
        yield marked[4], "square", marked
    if len(expr) == 6 and head == "BSpAvoid":
        yield marked[5], "prime-exclusion", marked
    if len(expr) == 7 and head in ("BOTotal", "BLWeight", "BInPass"):
        label = head
        if isinstance(expr[4], tuple):
            if expr[4][:1] == ("BLIndex",):
                label = "index-total"
            elif expr[4][:1] == ("BODiv",):
                label = "next-" + head
        yield marked[5], label, marked
    if head == "BOScan" and len(expr) == 8 and isinstance(expr[4], tuple):
        if expr[4][:4] == ("BLRest", "Q", "e", "o"):
            source = expr[4][4]
            next_row = isinstance(source, tuple) and source[:1] == ("BODiv",)
            yield marked[4][-1], "next-middle-scan" if next_row else "middle-scan", marked


def branches(text):
    """Yield compatible sets of source clauses. Never merge alternatives,
    the two sides of an equivalence or distinct universal instantiations.
    """
    form = grouped(text)
    first = form.index(":=" if form[0] == "def" else ":")
    serial = itertools.count(1)

    def facts(expr, env, role):
        expr = unwrap(expr)
        if operator(expr)[0] in ("→", "↔", "∨"):
            return ()
        return tuple((slot, tag, atom, role) for clause in atoms(expr)
                     for slot, tag, atom in guards(clause, env) if isinstance(slot, str))

    def walk(expr, env, seen, role):
        expr = unwrap(expr)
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
        op, idx = operator(expr)
        if op in ("↔", "∨"):
            yield from walk(expr[:idx], env, seen, role)
            yield from walk(expr[idx + 1:], env, seen, role)
        elif op == "→":
            condition = expr[:idx]
            if operator(unwrap(condition))[0] or unwrap(condition)[:1] == ("∀",):
                yield from walk(condition, env, seen, "nested")
            yield from walk(expr[idx + 1:], env, seen + facts(condition, env, "if"), role)
        elif op == "∧":
            clauses = list(atoms(expr))
            here = seen + tuple(f for clause in clauses for f in facts(clause, env, role))
            yield here
            for clause in clauses:
                if operator(clause)[0] or clause[:1] in (("∀",), ("∃",)):
                    yield from walk(clause, env, here, role)
        else:
            yield seen + facts(expr, env, role)

    params = ()
    if form[0] == "theorem":
        for binder in form[2:first]:
            if isinstance(binder, tuple) and ":" in binder:
                premise = binder[binder.index(":") + 1:]
                if operator(unwrap(premise))[0] or unwrap(premise)[:1] == ("∀",):
                    yield from walk(premise, {}, params, "nested")
                params += facts(premise, {}, "if")
    yield from walk(form[first + 1:], {}, params, "body")


def audit_scopes():
    """Prevent the same spelled name from joining unrelated branches."""
    head = "def Test : Prop := "
    nz, ne = "¬ SameRow Q n o", "¬ SameRow Q n e"
    def together(s):
        for branch in branches(head + s):
            if any({"nonunit", "nonzero"} <= {tag for key, tag, *_ in branch if key == slot}
                   for slot, *_ in branch):
                return True
        return False
    require(together("∀ n, " + nz + " → (" + ne + " → R n)"), "Lost a nested restriction")
    for op in ("∨", "↔"):
        require(not together(f"∀ n, {nz} {op} {ne}"), "Merged alternatives")
    require(not together(f"(∀ n, {nz}) ∧ (∀ n, {ne})"), "Merged two distinct binders")
    require(not together(f"∀ n, {nz} → ∀ n, {ne}"), "Missed shadowing")
    require(not together(f"(R n → T n ∧ {nz}) ∧ (S n → {ne})"), "Lifted a conditional conjunct")
    require(together(f"{nz} → R n ∧ ({ne} → A n ∧ B n)"), "Lost an implication in a conjunction")


def restrictions(sources, window, with_total, full):
    audit_scopes()
    groups = defaultdict(set)
    per_name = defaultdict(set)
    repeated = set()
    exact_duplicates = set()
    for name, (_, text) in sorted(sources.items()):
        # Check raw spellings too. A function restricting which entries
        # are kept can contain a test even where it is no endpoint premise.
        literal = set(re.findall(r"¬ SameRow Q (\w+) e\b", text))
        literal.update(re.findall(r"¬ SameRow Q e (\w+)\b", text))
        filters = set(re.findall(r"fun (\w+) => ¬ SameRow Q \1 e\b", text))
        if filters:
            groups["nonunit within a filter"].add(name)
        scoped = set()
        for branch in branches(text):
            counts = Counter(branch)
            two = {slot for slot, tag, *_ in counts if tag == "two"}
            local = defaultdict(set)
            for (slot, tag, atom, role), times in counts.items():
                if times > 1:
                    exact_duplicates.add((name, slot, tag, role))
                local[slot].add((tag, role))
                if tag == "at-least" and atom[4] in two:
                    local[slot].add(("at-least-two", role))
            for slot, tags in local.items():
                var = slot.split("@")[0]
                labels = {tag for tag, _ in tags}
                if len(labels) >= 2 and var == "n":
                    groups["same n with at least two labels"].add(name)
                    if labels - {"count", "nonzero"}:
                        groups["same n beyond count and positivity"].add(name)
                if "nonunit" in labels:
                    scoped.add(var)
                    groups["nonunit in either argument order"].add(name)
                    if {"count", "nonzero"} <= labels:
                        groups["count, positive and nonunit"].add(name)
                    if var == "n":
                        groups["literal n nonunit"].add(name)
                        if {"count", "nonzero"} <= labels:
                            groups["literal n count, positive and nonunit"].add(name)
                    if {"middle-scan", "index-total"} <= labels:
                        groups["nonunit with middle scan and index total"].add(name)
                    if {"middle-scan", "next-middle-scan", "BOTotal", "next-BOTotal",
                            "BLWeight", "next-BLWeight", "BInPass"} <= labels:
                        groups["two layers on the same nonunit endpoint"].add(name)
                for tag in ("above-one", "at-least-two", "prime"):
                    if tag in labels:
                        groups[tag].add(name)
                if "nonunit" in labels or "above-one" in labels or "at-least-two" in labels or (
                        var == "n" and len(labels) >= 2 and (full or NS+name in with_total)):
                    record = (slot, frozenset(tags))
                    if record in per_name[name]:
                        repeated.add((name, slot))
                    per_name[name].add(record)
        require(literal == scoped | filters, "Check the scope of nonunit clauses in " + name)
    require({"BBGrowth", "BBMiddle", "bl_cut"} <= groups["nonunit with middle scan and index total"],
            "Missing same-endpoint restrictions on the middle sum")
    require({"BBGrowth", "BBMiddle", "bb_lower", "bl_cut"} <= groups["literal n count, positive and nonunit"],
            "Lost a count or nonunit condition")
    require("bb_middle_after" in groups["literal n nonunit"], "Lost the joint cutoff")
    if "bzb_jump" in sources:
        require("bzb_jump" in groups["two layers on the same nonunit endpoint"],
                "Missing a layer in bzb_jump")
    print("Endpoint labels | if = premise, body = conjunct or output, nested = inside a premise.")
    print("Positive nonunit counts are at least two. A nonunit alone need not be positive.")
    print("Primality and direct lower comparisons are reported separately.")
    for key in ("same n with at least two labels", "same n beyond count and positivity",
                "nonunit in either argument order", "nonunit within a filter", "count, positive and nonunit",
                "literal n nonunit", "literal n count, positive and nonunit",
                "nonunit with middle scan and index total", "two layers on the same nonunit endpoint",
                "above-one", "at-least-two", "prime"):
        hits = groups[key]
        print("Class", key, len(hits), "joint growth", sum(NS+n in window for n in hits),
              "joint total", sum(NS+n in with_total for n in hits),
              *(sorted(hits) if full or len(hits) <= 16 else ()))
    print("Repeated contexts collapsed at", len(repeated), "declaration and binder pairs")
    print("Duplicate tracked atoms on one branch", len(exact_duplicates))
    for row in sorted(exact_duplicates):
        print("Duplicate", *row)
    for name, seen in sorted(per_name.items()):
        # Distinct branches may have identical visible labels. Report a
        # maximal set once without ever taking the union of two branches.
        for slot, tags in sorted(seen, key=lambda r: (r[0], sorted(r[1]))):
            if any(other == slot and tags < more for other, more in seen):
                continue
            print("Same binder", name, slot, *(f"{tag}({role})" for tag, role in sorted(tags)))
    return (groups["nonunit in either argument order"] | groups["nonunit within a filter"]
            | groups["above-one"] | groups["at-least-two"])


def block(rows, sources, also):
    for consumer, suppliers in (
            ("bb_layer", ("bb_growth", "bb_middle", "bb_negligible")),
            ("bb_growth", ("bb_lower", "bl_cut")),
            ("bb_middle", ("bl_cut", "bb_middle_after"))):
        require({NS+n for n in suppliers} <= set(rows[NS+consumer][3]),
                "Recheck proof suppliers of " + consumer)
        print("Proof references", consumer, *suppliers)
    for name, clauses in {
        "BBLayer": ("BOFades Q e o (BUCoeff Q e o A B h) j ↔ BBMiddle Q e o G",
                    "BUIndependent Q e o A B l → BBGrowth Q e o G"),
        "BBGrowth": ("CountDvd Q e o p n → ¬ CountDvd Q e o p g",
                     "IntrinsicSum Q u s v → IntrinsicSum Q v r t → Within Q e o t z"),
        "BBMiddle": ("IntrinsicSum Q s x z", "am_mul Q e o k x y → am_mul Q e o n n r → Box Q e o y r"),
        "bl_cut": ("IntrinsicSum Q s c t", "IntrinsicSum Q u t z"),
    }.items():
        require(all(clause in sources[name][1] for clause in clauses), "Recheck equation " + name)
    print("BBLayer | j is the row depth. The positive independent length l may differ from j.")
    print("At n ≥ 2 let T be the full total, S the middle scan, W the last weight and Z the index total.")
    print("bl_cut | T + (S + W) = Z. The middle scan excludes both the unit and the last spacing.")
    print("BBGrowth | On n avoiding prime divisors of g, T + S + r ≤ Z reduces to r ≤ W.")
    print("BBMiddle | It takes X with S + X = Z and requires k |X| ≤ n² at every late n.")
    print("Thus X = T + W. BBNegligible makes W small at that scale. bb_middle proves the equivalence.")
    print("The displayed lower bound on W supplies no upper estimate of |T + W| in this calculation.")
    if "bzb_growth" in sources:
        also.update({"bzb_growth", "bzb_jump_read", "bzb_jump", "bzb_jump_low",
                     "BZbWindow", "bzb_window", "BZbJoint"})
        print("bzb_growth derives BBGrowth on every nonsingular layer without a positive independent length.")
        print("bzb_jump | For U = T + S and V the next layer's analogous sum, U + q = V.")
        print("The same q satisfies W_next + q = W. Neither endpoint sum is bounded by that identity.")
        print("BZbWindow keeps the late, prime-exclusion and last-weight conditions on the same n.")
        print("Its final Box tests k |Z - S| against n². bzb_window identifies this test with fading.")
    print("These traces check explicit clauses. They cannot exclude a further argument using other results.")
    for name in (*EXPAND, *sorted(also - set(EXPAND))):
        print("Source", *sources[name])


def inspect(saved, full=False):
    print("Inventory", saved.name)
    rows, records, sources = inventory(saved)
    duplicates(rows, sources)
    window, with_total = joint(rows, records, sources, full)
    related = restrictions(sources, window, with_total, full)
    block(rows, sources, related if full else {"BJMirror"})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--ledger", choices=("previous", "current", "auto"), default="auto")
    cli.add_argument("--full", action="store_true", help="show all paths and nonunit declarations")
    args = cli.parse_args()
    ready = all((SAVED / filename).is_file() for filename in ("summary.json", "kernel.json.gz"))
    current = args.ledger == "current" or (args.ledger == "auto" and ready)
    inspect(SAVED if current else supplier.SAVED, args.full)
