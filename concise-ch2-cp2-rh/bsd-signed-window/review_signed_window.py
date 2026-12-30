"""Review the joint restrictions on a single row, family and depth.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_signed_window import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
from review_doubling_tail import (check_alternative, check_prefix_rank, check_rank, dependency_path,
                                  frontier, index, measurements)


def statements():
    """Read definitions and signatures from the same ledger as the proof graph."""
    sources = json.loads((SAVED / "summary.json").read_text())["sources"]
    declaration = re.compile(r"^(def|theorem) (\w+)\b.*?(?=^(?:def |theorem |/|#|variable |end\b|set_option )|\Z)",
                             re.M | re.S)
    for filename, digest in sources.items():
        if not filename.startswith("bsd-"):
            continue
        raw = (ROOT / filename).read_bytes()
        require(sha(raw) == digest, "Changed source " + filename)
        text = raw.decode()
        for match in declaration.finditer(text):
            kind, name = match[1], match[2]
            statement = match[0].strip()
            if kind == "theorem":
                # Skip named arguments inside parentheses in a signature.
                level = 0
                for tok in re.finditer(r"[(){}⦃⦄\[\]]|:=", statement):
                    token = tok[0]
                    if token == ":=":
                        if not level:
                            statement = statement[:tok.start()].strip()
                            break
                    else:
                        level += 1 if token in "({⦃[" else -1
                else:
                    raise ValueError("Missing proof delimiter for " + name)
            line = text.count("\n", 0, match.start()) + 1
            yield kind, name, f"{filename}#L{line}", statement


def bodies(names, theorems=False):
    found = {}
    for kind, name, location, text in statements():
        if name in names and (kind == "theorem") == theorems:
            require(name not in found, "Ambiguous declaration " + name)
            found[name] = f"{location}\n{text}"
    require(found.keys() == names, "Missing declaration " + str(names - found.keys()))
    return found


def same_row_mentions():
    """Find literal links to the actual coefficient before expanding dependencies."""
    coeff = "(BUCoeff Q e o A B h)"
    path = re.compile(r"BORepeat Q e o " + re.escape(coeff) + r" (\w+) (\w+)\b")
    groups = {
        "Depth zero on the original coefficient": set(),
        "Actual divisor row with a literal square test": set(),
        "Actual divisor row with both outcomes on that row": set(),
        "Actual divisor row and advancement at its own depth": set(),
        "Actual divisor row, advancement at its own depth and next square test": set(),
        "Independence and fading with matching depth names on the original coefficient": set(),
        "Direct equivalence of independence and fading on that coefficient": set(),
    }
    zero, square, outcome, advance, successor, paired, equivalent = groups.values()
    for _, name, _, text in statements():
        line = " ".join(text.split())
        if f"BOThin Q e o {coeff}" in line or re.search(
                r"BOFades Q e o " + re.escape(coeff) + r" o\b", line):
            zero.add(name)
        for depth in re.findall(r"BUIndependent Q e o A B (\w+)\b", line):
            if re.search(r"BOFades Q e o " + re.escape(coeff) + rf" {depth}\b", line):
                paired.add(name)
                point = f"BUIndependent Q e o A B {depth}"
                fades = f"BOFades Q e o {coeff} {depth}"
                if f"{point} ↔ {fades}" in line or f"{fades} ↔ {point}" in line:
                    equivalent.add(name)
        for hit in path.finditer(line):
            depth, row = hit.groups()
            # Do not conflate a previous, separately quantified depth with
            # this path (e.g. the two distinct binders called i in BPoResult).
            tail = line[hit.end():]
            if re.search(rf"BOThin Q e o {row}\b", tail):
                square.add(name)
            if f"BYbSmall Q e o {row} " in tail and f"BXqSpike Q e o {row} " in tail:
                outcome.add(name)
            if re.search(rf"BUAdvance Q e o A B {depth}\b", tail):
                advance.add(name)
                if f"BOThin Q e o (BODiv Q e o {row})" in tail:
                    successor.add(name)
        if name == "bye_rank":
            check_prefix_rank(text)
        if name == "byd_rank":
            check_rank(text)
        if name == "byc_alternative":
            check_alternative(text)
    require("BUClaim" in equivalent and "BUStep" in successor and "BUStep" in zero,
            "Missing original rank test or successor conjunction")
    require("byc_alternative" in outcome, "Missing comparison on the actual divisor row")
    return groups


# Inspect both the original target and the right sides of the named reductions.
REDUCTIONS = ("BUStep", "BLQuestion", "BKQuestion", "BEQuestion", "BMoTest",
              "BRvTest", "BVClaim", "BSgClaim")


def target_references(rows):
    """Cross-check the kernel's direct references against the full source inventory."""
    sources = {NS+name: (kind, name, location, " ".join(stmt.split()))
               for kind, name, location, stmt in statements() if NS+name in rows}
    targets = ["BUBSD", "BUClaim", *REDUCTIONS, "BUAdvance", "BMvMeet", "BYpEmpty", "BXqSupply",
               "BCrFixed", "BViRead", "BGdRank", "BWsRun",
               "BQtFace", "BYuChoice", "BYuWindow", "BYuHit", "BYuInsert", "BYuMeet", "BYuRank"]
    for target in targets:
        kernel = {name for name, row in rows.items()
                  if NS+target in row[3 if row[1] == "definition" else 4]}
        word = re.compile(r"\b"+target+r"\b")
        matches = {name for name, entry in sources.items() if entry[1] != target and word.search(entry[3])}
        require(kernel == matches, "Unmatched kernel references to " + target + str(kernel ^ matches))
        yield target, [sources[name] for name in sorted(matches)]


def reduction_context(target, text):
    """Return the immediate enclosing comparison, flagging any fresh occurrence."""
    use = target + " Q e o"
    if text.count(use) != 1:
        return "inspect"
    head = text.split(use)[0]
    if head.endswith("BUClaim Q e o A B h ↔ "):
        return "BUClaim"
    if head.endswith("BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B → "
                     "∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → "):
        return "BUBSD"
    return "inspect"


def restrictions():
    """Check the order of quantifiers as well as the identities of the witnesses."""
    return {
        "BUReading": ("BORepeat Q e o (BUCoeff Q e o A B h) s G →",
                      "BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H) ↔ SameRow Q s t"),
        "BQtFace": ("SameRow Q a l", "∀ t a b, BQtSide", "BUFree Q e o A B C a",
                    "BVPick Q e o A B j (BUSpan Q e o A B C a) (BVInsert Q F a b)"),
        "BYuChoice": ("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →",
                      "∀ k x u l a m N", "Within Q e o a x", "Within Q e o x n ∧ Within Q e o n m",
                      "BOTotal Q e o G n z", "¬ Box Q e o z v) ∨ ∃ p, BYuPower Q e o A B h t N p"),
        "BYuHit": ("BYuPower Q e o A B h t N p ∧ U' p ∧ BXqGrid Q e o A B h p",
                   "BLjPair Q e o (BUCoeff Q e o A B h) E p", "BXqFirst Q e o (BUCoeff Q e o A B h) p b",
                   "∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → Within Q e o j E →",
                   "BXqFirst Q e o H p c ∧ BYuOften Q e o H"),
        "BYuOften": ("∀ l,", "∃ u v,", "∀ b,", "∃ r s,", "∀ m a x c,", "BClLoss Q e o G m a x c",
                     "am_mul Q e o u c t ∧ am_mul Q e o v c j", "Within Q e o z t ∧ Within Q e o a j"),
        "BYuInsert": ("∃ R S l k,", "∀ G, BORepeat", "BOAgree Q e o (BOTotal Q e o (BODiv Q e o G))",
                      "∀ V', BVOutside Q e o V'", "BQtFace Q e o A B h j l k x C F G R S p ∧ V' p"),
        "BYuMeet": ("∃ C F G R S x l k,", "∀ E t,", "∃ p r N,", "BYuHit Q e o A B h E r N",
                    "BQtFace Q e o A B h j l k x C F G R S p ∧ ¬ CountDvd Q e o p t) p"),
        "BYuRank": ("BYuMeet Q e o A B h q i j ↔ BUIndependent Q e o A B j ∧ BXqSupply",
                    "∀ s G k, BORepeat Q e o (BUCoeff Q e o A B h) s G →", "BEAfter Q e o G e k →",
                    "∀ q i j,", "BYuMeet Q e o A B h q i j ↔ BUIndependent Q e o A B j"),
        "BUStep": ("BOThin Q e o (BUCoeff Q e o A B h) ∧", "∀ s G, BORepeat Q e o (BUCoeff Q e o A B h) s G →",
                   "BOThin Q e o (BODiv Q e o G) ↔ BUAdvance Q e o A B s"),
    }


def check_order(name, definition, ordered):
    line, cursor = " ".join(definition.split()), 0
    for part in ordered:
        start = line.find(part, cursor)
        require(start >= cursor, "Recheck binding in " + name + " at " + part)
        cursor = start + len(part)


def inspect():
    from review_paired_loss import advancement, initial_tests

    rows = index(SAVED)
    anchor = points.lock.closure(rows, points.lock.ANCHOR)
    core = points.lock.closure(rows, CORE_ENTRY)
    aggregate = points.lock.closure(rows, ENTRY)
    require(anchor < core < aggregate, "Incorrect closure")
    for label, deps in (("Datum", anchor), ("Direct", core), ("Combined", aggregate)):
        print(label, len(deps), "declarations,", sum(rows[n][1] == "theorem" for n in deps), "theorems")
    groups = same_row_mentions()
    for label, group in groups.items():
        print(label, len(group), *sorted(group))
    scopes = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    common = scopes["BUIndependent"] & (scopes["BUCoeff"] | scopes["BOFades"])
    require(common == {"BUError"}, "Recheck the common RH definitions")
    print("Shared RH definitions of the two readings", *sorted(common))
    focus = {"BUIndependent", "BVPick", "BUFree", "BUError", "BUCoeff", "BOTotal",
             "BQtFace", "BEAfter", "BOThin", "BOFades", "BXqSupply", "BYuMeet", "BUBSD"}
    for name in ("BQtFace", "BYuChoice", "BYuHit", "BYuMeet", "BYuRank", "byu_meet", "byu_supply"):
        print("Expanded statement", name, *sorted(scopes[name] & focus))
    # These earlier source clauses are pinned by check_predecessors.
    for test in (initial_tests(rows), advancement(scopes)):
        for record in test:
            print(*record)
    for left in ("BUIndependent", "BUFree", "BUAdvance", "BXqSupply", "BYuMeet", "BQtFace"):
        for right in ("BOThin", "BOFades", "BOTotal", "BEAfter"):
            joint = frontier(scopes, left, right)
            print("Innermost", left, right, len(joint), *sorted(joint))
    selected = {"bu_reading", "bu_universal", "bu_step", "BUClaim", "BUBSD", "BUFree", "BUIndependent",
                "BOFades", "BOThin", "BYpSpan", "BYpQuiet", "byp_rank", "byp_fades", "bmd_uniform", "BMdGrowth", "bzk_rank", "bmv_meet", "BYpEmpty", "BGdSame", "bu_mask"}
    for target, matches in target_references(rows):
        print("References", target, len(matches), *(entry[1] for entry in matches))
        if target == "BUBSD":
            for _, name, _, text in matches:
                tag = "equivalence" if text.count("BUBSD Q e o ↔") == text.count("BUBSD") else "inspect"
                print("BUBSD", name, tag)
        if target in REDUCTIONS:
            for _, name, _, text in matches:
                print("Reduction", target, name, reduction_context(target, text))
        if target in {"BUBSD", "BUClaim", "BUAdvance", *REDUCTIONS}:
            selected.update(entry[1] for entry in matches)
    for name, deps in DIRECT.items():
        require(all(qualified(d) in rows[NS+name][3] for d in deps), "Missing supplier for " + name)
    for name in ("byu_direct", "byu_hit", "byu_supply", "byu_meet", "byu_rank", "byu_return"):
        for target in ("BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BOThin", "BOFades", "BUBSD"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    rules = restrictions()
    for name, definition in bodies(set(rules)).items():
        check_order(name, definition, rules[name])
    for kind, name, location, source in statements():
        if name in selected or name in rules or location.startswith("bsd-signed-window/"):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
