"""Review the joint restrictions on a single row, family and depth.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import gzip
import json
import re

from check_square_descent import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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


def generated_references(rows, target):
    """Recognize only the pattern match in bsz_down's positivity proof."""
    if target != "BInPass":
        return {}
    helper, owner = NS+"bsz_down.match_1", NS+"bsz_down"
    users = {n for n, row in rows.items() if helper in row[3]}
    require(helper in rows and rows[helper][1] == "definition" and NS+target in rows[helper][4]
            and users == {owner} and rows[owner][1] == "theorem"
            and NS+target in rows[owner][4] and helper not in rows[owner][4],
            "Changed BInPass match helper or owner")
    return {helper: owner}


def target_references(rows):
    """Cross-check the kernel's direct references against the full source inventory."""
    sources = {NS+name: (kind, name, location, " ".join(stmt.split()))
               for kind, name, location, stmt in statements() if NS+name in rows}
    targets = ["BUBSD", "BUClaim", *REDUCTIONS, "BUAdvance", "BMvMeet", "BYpEmpty", "BXqSupply",
               "BCrFixed", "BViRead", "BGdRank", "BWsRun",
               "BQtFace", "BYuChoice", "BYuWindow", "BYuHit", "BYuInsert", "BYuMeet", "BYuRank",
               "BYvCore", "BYvJoint", "BYvFace", "BYvThree", "BYvGrid", "BYvReturnRun", "BInPass"]
    for target in targets:
        kernel = {name for name, row in rows.items()
                  if NS+target in row[3 if row[1] == "definition" else 4]}
        word = re.compile(r"\b"+target+r"\b")
        matches = {name for name, entry in sources.items() if entry[1] != target and word.search(entry[3])}
        generated = generated_references(rows, target)
        require(set(generated.values()) <= matches, "Missing match owner in source for " + target)
        expected = matches | generated.keys()
        require(kernel == expected, "Unmatched kernel references to " + target + str(kernel ^ expected))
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
    return {
        "BUReading": ("BOData Q e o (BUCoeff Q e o A B h)", "∀ s G, BORepeat Q e o (BUCoeff Q e o A B h) s G",
                      "∀ p N R S v,", "BUCount Q e o A B p N", "IntrinsicSum Q R s S → G p v → IntrinsicSum Q N v S",
                      "∀ t H, BORepeat Q e o (BUCoeff Q e o A B h) t H",
                      "BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H) ↔ SameRow Q s t"),
        "BOThin": ("∀ m,", "∃ b,", "∀ x u y z,", "Within Q e o b x → BOTotal Q e o G x u",
                   "am_mul Q e o m u y → am_mul Q e o x x z → Box Q e o y z"),
        "BOFades": ("∃ G, BORepeat Q e o F k G ∧ BOThin Q e o G",),
        "BQtFace": ("SameRow Q a l", "IntrinsicSum Q d l c", "BCuTrace Q e o A B k S p a ↔ BUCoeff Q e o A B h p a",
                    "∀ t a b, BQtSide Q e o A B p R S t → S a b → BVCell Q e o p a b t →",
                    "BUPoint Q e o A B a b ∧ BUFree Q e o A B C a ∧ BVFresh Q F a ∧",
                    "BVPick Q e o A B j (BUSpan Q e o A B C a) (BVInsert Q F a b)",
                    "BUSpan Q e o A B C a u ↔ BUSpan Q e o A B C x u", "BPyStep Q e o A B p F G a b"),
        "BUClaim": ("∀ s, rc_count Q e o s", "BUIndependent Q e o A B s ↔ BOFades Q e o (BUCoeff Q e o A B h) s",),
        "BUStep": ("BOThin Q e o (BUCoeff Q e o A B h) ∧", "∀ s G, BORepeat Q e o (BUCoeff Q e o A B h) s G →",
                   "BOThin Q e o (BODiv Q e o G) ↔ BUAdvance Q e o A B s"),
        "BYvThree": ("∃ x y z,", "BOTotal Q e o G t x", "BOTotal Q e o (BInPass Q e o G) t y",
                     "BOTotal Q e o (BODiv Q e o G) t z", "IntrinsicSum Q x y z",
                     "BEBox Q e o m e t x", "BEBox Q e o m e t y", "BEBox Q e o m e t z"),
        "BYvReturnRun": ("∀ m,", "∃ b,", "∀ c s N,", "Within Q e o b c → IntrinsicSum Q c e s → am_mul Q e o c s N",
                         "∃ n r l,", "Smaller Q e o c n ∧ Within Q e o n N", "BWnRoot Q e o n r ∧ IntrinsicSum Q r r l",
                         "∀ j t,", "IntrinsicSum Q n j t → BYvThree Q e o G m t", "∀ d,", "Within Q e o d r",
                         "∃ a,", "CountDvd Q e o d a", "Smaller Q e o n a", "Within Q e o b d ∧ IntrinsicSum Q n b a",
                         "∀ i t,", "IntrinsicSum Q a i t → BYvThree Q e o G m t"),
        "BYvCore": ("∀ A B h,", "BUMask Q e o A B h", "∀ i j G,", "BORepeat Q e o (BUCoeff Q e o A B h) i G",
                    "IntrinsicSum Q i e j → BOFades Q e o (BUCoeff Q e o A B h) j → BYvReturnRun Q e o G"),
        "BYvGrid": ("∀ d,", "CountDvd Q e o p d", "∃ c s N n a,", "am_mul Q e o d d c", "IntrinsicSum Q c e s",
                    "am_mul Q e o c s N", "Smaller Q e o c n ∧ Within Q e o n N", "CountDvd Q e o d a",
                    "Smaller Q e o n a", "Within Q e o b d ∧ IntrinsicSum Q n b a",
                    "∀ i t,", "Within Q e o i d → IntrinsicSum Q a i t → BYvThree Q e o G m t"),
        "BYvFace": ("∃ C F R S x l k,", "rpow_at Q e o q i l", "rpow_at Q e o q j k",
                    "∀ m E t,", "∃ p r N,", "BYuHit Q e o A B h E r N", "BQtFace Q e o A B h j l k x C F G R S p",
                    "¬ CountDvd Q e o p t ∧ BYvGrid Q e o G m p) p"),
        "BYvJoint": ("∀ q i j G,", "BORepeat Q e o (BUCoeff Q e o A B h) i G", "IntrinsicSum Q i e j",
                     "BOFades Q e o (BUCoeff Q e o A B h) j →", "BUIndependent Q e o A B j ↔ BYvFace Q e o A B h q i j G")
    }


def joint_conclusions():
    # The conclusion after the hypotheses matters even when the same
    # bivariate tests occur on a single curve and at the same depth.
    return {
        "bmv_meet": "BMvMeet Q e o A B h i t ↔ BUIndependent Q e o A B i ∧ BOFades Q e o (BUCoeff Q e o A B h) i",
        "byu_meet": "BYuMeet Q e o A B h q i j ↔ BUIndependent Q e o A B j ∧ BXqSupply Q e o (BUCoeff Q e o A B h)",
        "byu_extract": "(face : BQtFace Q e o A B h j l k x C F G R S p) : BUIndependent Q e o A B j",
        "byv_extract": "(meet : BYvFace Q e o A B h q i j G) : BUIndependent Q e o A B j",
    }


def check_order(name, definition, ordered):
    line, cursor = " ".join(definition.split()), 0
    for part in ordered:
        start = line.find(part, cursor)
        require(start >= cursor, "Recheck binding in " + name + " at " + part)
        cursor = start + len(part)


def joint_scope(tests):
    return bool(tests & {"BOThin", "BOFades"} and tests & {"BUIndependent", "BUAdvance", "BUFree"})


def joint_inputs(rows, records, scopes):
    """Look through definition aliases in each proof's elaborated arguments.

    A test can occur under a negation or an implication. Print where it
    occurs and keep the complete statements for a polarity check.
    """
    interest = {"BUIndependent", "BUAdvance", "BUFree", "BUClaim", "BUStep", "BUBSD",
                "BOThin", "BOFades", "BQtFace", "BYvFace", "BEAfter"}
    for fullname, args in records.items():
        if not fullname.startswith(NS):
            continue
        name = fullname[len(NS):]
        tests = scopes[name] & interest
        if not joint_scope(tests):
            continue
        require(rows[fullname][1] == "theorem", "Unexpected declaration for " + name)
        by_argument = {}
        for binder, _, _, terms in args:
            mentions = set()
            for term in terms:
                if term.startswith(NS):
                    mentions.update(scopes[term[len(NS):]] & interest)
            if mentions:
                by_argument[binder] = sorted(mentions)
        yield name, sorted(tests), by_argument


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
    for name in ("BQtFace", "BYvCore", "BYvFace", "BYvJoint", "byv_span", "byv_extract", "byv_face"):
        print("Expanded statement", name, *sorted(scopes[name] & focus))
    # These earlier source clauses are pinned by check_predecessors.
    for test in (initial_tests(rows), advancement(scopes)):
        for record in test:
            print(*record)
    for left in ("BUIndependent", "BUFree", "BUAdvance", "BXqSupply", "BYuMeet", "BQtFace"):
        for right in ("BOThin", "BOFades", "BOTotal", "BEAfter"):
            joint = frontier(scopes, left, right)
            print("Innermost", left, right, len(joint), *sorted(joint))
    records = {r[0]: r[1] for r in json.loads(gzip.decompress((SAVED / "kernel.json.gz").read_bytes()))[1]}
    candidates = list(joint_inputs(rows, records, scopes))
    # Include all statements reached via definitions. A direct-reference
    # filter would, for example, skip bu_general and bpf_chain.
    joint = {n for n, deps in scopes.items() if joint_scope(deps)}
    definitions = {n for n in joint if rows[NS+n][1] == "definition"}
    require(joint - definitions == {n for n, _, _ in candidates}, "Missing joint statements")
    require(joint <= {name for _, name, _, _ in statements()}, "Missing source for a joint declaration")
    print("Joint signature inventory", len(candidates), "theorems,", len(definitions), "definitions")
    for name, tests, binders in candidates:
        print("Joint statement", name, tests, "named inputs", binders)
    selected = {"bu_reading", "bu_universal", "bu_step", "BUClaim", "BUBSD", "BUFree", "BUIndependent",
                "BOFades", "BOThin", "BYpSpan", "BYpQuiet", "byp_rank", "byp_fades", "bmd_uniform", "BMdGrowth", "bzk_rank", "bmv_meet", "BYpEmpty", "BGdSame", "bu_mask"}
    selected.update(joint)
    for target, matches in target_references(rows):
        for helper, owner in generated_references(rows, target).items():
            print("Generated reference", target, helper[len(NS):], "in proof of", owner[len(NS):])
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
    for name in ("byv_direct", "byv_span", "byv_extract", "byv_face", "byv_joint", "byv_return"):
        for target in ("BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BOThin", "BOFades", "BUBSD"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    rules = restrictions()
    conclusions = joint_conclusions()
    for name, statement in bodies(set(conclusions), theorems=True).items():
        require(" ".join(statement.split()).endswith(conclusions[name]), "Changed comparison in " + name)
        selected.add(name)
        print("Conjunction review", name, conclusions[name])
    for name, definition in bodies(set(rules)).items():
        check_order(name, definition, rules[name])
    for kind, name, location, source in statements():
        if name in selected or name in rules or location.startswith("bsd-square-descent/"):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
