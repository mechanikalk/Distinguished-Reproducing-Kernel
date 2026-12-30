"""Review the signed column counts, prime omissions and joint rank test.

Keep source clauses, expanded statements, elaborated inputs and proof
references separate. A search by literal row names can miss renamed
binders and does not decide what follows from the datum.
"""
import gzip
import json
import re

from check_column_pairs import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
from review_cross_difference import (
    check_order as ordered_parts, generated_references, joint_conclusions as earlier_conclusions,
    joint_scope, reduction_context, restrictions as earlier_restrictions,
    joint_inputs, mass_scope, REDUCTIONS, check_alternative, check_prefix_rank,
    check_rank, dependency_path, frontier, index, measurements,
)


def statements():
    """Read definitions and signatures from the same ledger as the proof graph."""
    sources = json.loads((SAVED / "summary.json").read_text())["sources"]
    yield from read_sources(sources)


def read_sources(sources):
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
        for axis in ("A", "o"):
            coeff = f"(BUCoeff Q e o {axis} B h)"
            path = re.compile(r"BORepeat Q e o " + re.escape(coeff) + r" (\w+) (\w+)\b")
            if f"BOThin Q e o {coeff}" in line or re.search(
                    r"BOFades Q e o " + re.escape(coeff) + r" o\b", line):
                zero.add(name)
            for depth in re.findall(rf"BUIndependent Q e o {axis} B (\w+)\b", line):
                if re.search(r"BOFades Q e o " + re.escape(coeff) + rf" {depth}\b", line):
                    paired.add(name)
                    point = f"BUIndependent Q e o {axis} B {depth}"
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
                if re.search(rf"BUAdvance Q e o {axis} B {depth}\b", tail):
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
    require({"BYzJoint", "byz_meet"} <= paired - equivalent and
            {"byz_pick", "byz_uniform"} <= square, "Check the shared depth and reading at A=0")
    return groups


def target_references(rows):
    """Cross-check the kernel's direct references against the full source inventory."""
    sources = {NS+name: (kind, name, location, " ".join(stmt.split()))
               for kind, name, location, stmt in statements() if NS+name in rows}
    targets = ["BUBSD", "BUClaim", *REDUCTIONS, "BUAdvance", "BMvMeet", "BYpEmpty", "BXqSupply",
               "BCrFixed", "BViRead", "BGdRank", "BWsRun",
               "BQtFace", "BYuChoice", "BYuWindow", "BYuHit", "BYuInsert", "BYuMeet", "BYuRank",
               "BYvCore", "BYvJoint", "BYvFace", "BYvThree", "BYvGrid", "BYvReturnRun", "BInPass",
               "BYqTail", "BYqBoth", "BYqPay", "BYwAll", "BYwCross", "BYwRed", "BYwCore", "BYwFace", "BYwJoint",
               "BYxMeet", "BYxClear", "BYxUniform", "BYxExact", "BYxCore", "BYxJoint",
               "BYyHit", "BYySub", "BYyChecks", "BYyChange", "BYyCopies", "BYyCore", "BYyJoint",
               "BMvPair", "BYdFlat", "BYdRecover", *COLUMN_RULES]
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


# Each tuple spells out the full body in binder order. Checking for
# intervening hypotheses matters in the all-primes and all-lists tests.
MOMENT = (
    "∃ b d s, BYzSum Q e o p (fun x s => BYzSum Q e o p (BYzEqual Q e o A p x) s) b ∧",
    "rc_count Q e o d ∧ IntrinsicSum Q p d b ∧ Within Q e o d v ∧",
    "BYzSum Q e o p (BYzTrace Q e o A p) o ∧",
    "BYzSum Q e o p (BYzProd Q e o (BYzTrace Q e o A p) (BYzTrace Q e o A p)) s ∧ am_mul Q e o p d s")
ONE = (
    "∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →",
    "∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o N n →",
    "BMvPick Q e o o B h i t e k n")
ALL = (
    "∀ k, rc_count Q e o k → ¬ SameRow Q k o →",
    "∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o N n →",
    "∀ p g H x, CountPrime Q e o p → ¬ CountDvd Q e o p h →",
    "am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o o B g) i H →",
    "BOTotal Q e o H n x → BEBox Q e o k e n x")
MEET = (
    "(BUIndependent Q e o o B k ∧ BOFades Q e o (BUCoeff Q e o o B h) k) ↔",
    "(∃ C D F R, BVPick Q e o o B i C F ∧ BVPick Q e o o B j D R ∧",
    "BYyChecks Q e o o B h i j k G C D F R) ∧ BYzMarks Q e o B h k G")

COLUMN_RULES = {
    "BYzSum": ("BOScan Q e o (fun i a => ∃ x, IntrinsicSum Q x e i ∧ F x a) o p s",),
    "BYzRoot": ("∃ (C : X → Prop) (j : X),",
                "BCvRow Q e o p C (fun y => ∃ t, IntrinsicSum Q a B t ∧ BCvRoot Q e o p y t) ∧",
                "CountRead Q e o C p v j"),
    "BYzCubic": ("∃ r s, hs_cube Q e o x r ∧ am_mul Q e o A x s ∧ IntrinsicSum Q r s a",),
    "BYzCol": ("∃ a, BYzCubic Q e o A x a ∧ BYzRoot Q e o p a B v",),
    "BYzProd": ("∃ a b, F x a ∧ G x b ∧ am_mul Q e o a b z",),
    "BYzTrace": ("∃ c, BYzSum Q e o p (BYzCol Q e o A p B) c ∧ IntrinsicSum Q c s p",),
    "BYzEqual": ("∃ a b, BYzCubic Q e o A x a ∧ BYzCubic Q e o A y b ∧",
                 "((BVAt Q e o p a b ∧ SameRow Q v e) ∨ (¬ BVAt Q e o p a b ∧ SameRow Q v o))"),
    "BYzCore": (
        "(∀ p u, CountPrime Q e o p → IntrinsicSum Q e e u → ¬ CountDvd Q e o p u →",
        "(∀ a b, Whole Q e o a → Whole Q e o b →",
        "∃ s, BYzSum Q e o p (BYzProd Q e o (BYzRoot Q e o p a) (BYzRoot Q e o p b)) s ∧",
        "(BVAt Q e o p a b → ∃ z, IntrinsicSum Q s e z ∧ IntrinsicSum Q p p z) ∧",
        "(¬ BVAt Q e o p a b → IntrinsicSum Q s e p)) ∧",
        "(∀ A v, Whole Q e o A → am_mul Q e o u p v →",
        " ".join(MOMENT) + ")) ∧",
        "(∀ A B h p, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h →",
        "CountPrime Q e o p → ¬ CountDvd Q e o p h →",
        "∃ a, BUCoeff Q e o A B h p a ∧ BYzTrace Q e o A p B a ∧",
        "∀ i G v, BORepeat Q e o (BUCoeff Q e o A B h) i G → G p v → IntrinsicSum Q a i v) ∧",
        "(∀ B h p a b u v k l m, Whole Q e o B → BUMask Q e o o B h →",
        "CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCoeff Q e o o B h p a →",
        "am_mul Q e o a a b → IntrinsicSum Q e e u → IntrinsicSum Q u e v →",
        "IntrinsicSum Q v v k → am_mul Q e o k u l → am_mul Q e o l p m → Within Q e o b m)"),
    "BMvPick": ("∃ p g H x, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧",
                "(∀ c, am_mul Q e o p b c → Within Q e o c n) ∧",
                "am_mul Q e o p h g ∧ BORepeat Q e o (BUCoeff Q e o A B g) i H ∧",
                "BOTotal Q e o H n x ∧ BEBox Q e o k e n x"),
    "BYzOne": ONE,
    "BYzAll": ALL,
    "BYzMarks": (
        "∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧",
        "∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →",
        "∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →",
        "∀ F R, BCuList Q e o o B i F → BCuList Q e o o B j R →",
        "∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →",
        "BYyHit Q e o o B p k (fun x y => F x y ∨ R x y) G →",
        "∀ a y z, BMvRead Q e o o B p k (fun x y => F x y ∨ R x y) G n a →",
        "am_mul Q e o m a y → am_mul Q e o n n z → Box Q e o y z"),
    "BYzJoint": (
        "∀ B h, Whole Q e o B → BUMask Q e o o B h → ¬ SameRow Q h o →",
        "∀ k G, BORepeat Q e o (BUCoeff Q e o o B h) k G →",
        "(BOFades Q e o (BUCoeff Q e o o B h) k ↔ BYzOne Q e o B h k) ∧",
        "(BOFades Q e o (BUCoeff Q e o o B h) k ↔ BYzAll Q e o B h k) ∧",
        "∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →",
        "(" + " ".join(MEET) + ")"),
    "BYzResult": ("BYyResult Q e o K L ∧ BYzCore Q e o ∧ BYzJoint Q e o",),
}


def restrictions():
    return {**earlier_restrictions(), **COLUMN_RULES}


def check_order(name, definition, ordered):
    ordered_parts(name, definition, ordered)
    if name in COLUMN_RULES:
        body = " ".join(definition.partition(":=")[2].split())
        require(body == " ".join(ordered), "Recheck binding in " + name + " including intervening clauses")


def joint_conclusions():
    mask = "(hB : Whole Q e o B) (mask : BUMask Q e o o B h)"
    live = mask + " (nh : ¬ SameRow Q h o)"
    path = "(path : BORepeat Q e o (BUCoeff Q e o o B h) i G)"
    at_k = live + " " + path.replace(" i G", " k G")
    return {
        **earlier_conclusions(),
        "byz_bound": "(hp : CountPrime Q e o p) (hA : Whole Q e o A) "
                     "(two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u) "
                     "(up : am_mul Q e o u p v) : " + " ".join(MOMENT),
        "byz_prime": "(hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B) "
                     "(mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h) "
                     "(obs : BUCoeff Q e o A B h p a) : BYzTrace Q e o A p B a",
        "byz_square": "(hp : CountPrime Q e o p) " + mask + " (keep : ¬ CountDvd Q e o p h) "
                      "(ab : BUCoeff Q e o o B h p a) (aa : am_mul Q e o a a b) "
                      "(two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v) "
                      "(six : IntrinsicSum Q v v k) (ku : am_mul Q e o k u l) "
                      "(lp : am_mul Q e o l p m) : Within Q e o b m",
        "byz_pick": live + " " + path + " (pick : " + " ".join(ONE) + ") : BOThin Q e o G",
        "byz_uniform": mask + " " + path + " (thin : BOThin Q e o G) : " + " ".join(ALL),
        "byz_tests": live + " " + path + " : "
                     "(BOFades Q e o (BUCoeff Q e o o B h) i ↔ BYzOne Q e o B h i) ∧ "
                     "(BOFades Q e o (BUCoeff Q e o o B h) i ↔ BYzAll Q e o B h i)",
        "byz_marks": at_k + " (all : BYzAll Q e o B h k) : BYzMarks Q e o B h k G",
        "byz_meet": at_k + " (hi : rc_count Q e o i) (hj : rc_count Q e o j) "
                    "(sum : IntrinsicSum Q i j k) : " + " ".join(MEET),
    }


def column_inputs(records, scopes):
    """Check each use of a test in an elaborated hypothesis, including aliases."""
    interest = {"BUMask", "BUCoeff", "BORepeat", "BMvPick", "BYzOne", "BYzAll",
                "BUIndependent", "BUFree", "BYyChecks", "BYyHit", "BYzMarks",
                "BOThin", "BOFades", "BUClaim", "BUBSD", "BUStep"}
    path = {"path": {"BORepeat", "BUCoeff"}}
    mask = {"mask": {"BUMask"}}
    expected = {
        "byz_bound": {},
        "byz_prime": {**mask, "obs": {"BUCoeff"}},
        "byz_square": {**mask, "ab": {"BUCoeff"}},
        "byz_pick": {**mask, **path, "pick": {"BMvPick", "BUCoeff", "BORepeat"}},
        "byz_uniform": {**mask, **path, "thin": {"BOThin"}},
        "byz_tests": {**mask, **path},
        "byz_marks": {**mask, **path, "all": {"BYzAll", "BUCoeff", "BORepeat"}},
        "byz_meet": {**mask, **path},
    }
    for name, wanted in expected.items():
        used = {}
        for binder, _, _, terms in records[NS + name]:
            hits = set()
            for term in terms:
                if term.startswith(NS):
                    hits.update(scopes[term[len(NS):]] & interest)
            if hits:
                used[binder] = hits
        require(used == wanted, "Recheck named inputs in " + name + " " + str(used))
        yield name, {arg: sorted(tests) for arg, tests in used.items()}


def origins(rows, scopes):
    for name in ("BYxMeet", "BYxClear", "BYxUniform", "BYyHit", "BYyFit",
                 "BYzCore", "BYzOne", "BYzAll"):
        require(not scopes[name] & {"BUPoint", "BUIndependent", "BUFree", "BOFades", "BOThin"},
                "Tests embedded in " + name)
    require({"BUPoint", "BCuList", "BYyHit", "BMvRead"} <= scopes["BYzMarks"] and
            not scopes["BYzMarks"] & {"BUIndependent", "BUFree", "BOFades", "BOThin"},
            "Check the list and hit requirements in BYzMarks")
    require({"BUCoeff", "BORepeat", "BYzTrace", "BYzEqual"} <= scopes["byz_direct"],
            "Missing prime comparison on the selected datum")
    require(not scopes["byz_tests"] & {"BUIndependent", "BUFree", "BUAdvance"},
            "Independence used in the omission tests")
    require({"BUIndependent", "BOFades", "BUCoeff", "BYyChecks", "BYzMarks"} <= scopes["byz_meet"],
            "Recheck the marked comparison")
    require(not scopes["BYzJoint"] & {"BUBSD", "BUClaim", "BUStep"},
            "New direct rank claim in the joint conclusion")
    for name, deps in DIRECT.items():
        for dep in deps:
            require(qualified(dep) in rows[NS+name][3], "Check supplier " + dep)
        print("Direct proof suppliers", name, *deps)
    print("All A, odd prime grid | byz_bound sums over B. The excess of equal cubic pairs fixes the square total.")
    print("All A, retained prime | byz_prime identifies the trace with the original coefficient.")
    print("A=0 scope | byz_square proves a² ≤ 12p at each retained prime. BYzJoint also requires a nonzero mask.")
    print("One prime | BYzOne fixes the precision and exclusion before the cutoff. The prime may vary with n.")
    print("Every prime | BYzAll fixes its cutoff before n and p. The mask becomes p·h before the same depth.")
    print("Marks | BYzMarks fixes a cutoff before n, the split, lists and prime. It applies only after BYyHit.")
    print("Shared row | byz_meet uses G in BYyChecks and BYzMarks at the depth of the original coefficient.")
    print("Implication gap | byz_meet characterizes independence AND fading. Neither direction of their equivalence follows from this conjunction alone.")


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
             "BQtFace", "BEAfter", "BOThin", "BOFades", "BXqSupply", "BYuMeet", "BUBSD",
             "BYqBoth", "BYqPay", "BYqTail", "BYwCross", "BYwAll", "BUChain", "BClLoss", "BYwFace", "BYwRed", "BSpRed",
             "BYyHit", "BYyChecks", "BYzOne", "BYzAll", "BYzMarks", "BYzCore", "BYzJoint"}
    for name in ("BQtFace", "BYvCore", "BYvFace", "BYvJoint", "byv_span", "byv_extract", "byv_face",
                 "BYwCore", "BYwJoint", "byw_fixed", "byw_lift", "byw_tail", "byw_loss", "byw_support", "byw_all",
                 "byw_core", "BYwFace", "byw_face", "byw_extract", "byw_joint",
                 "byx_rank", "byx_uniform", "byx_tail", "BYxJoint", "byy_rank", "byy_together",
                 "byz_core", "byz_pick", "byz_uniform", "byz_tests", "byz_marks", "byz_meet", "BYzJoint"):
        print("Expanded statement", name, *sorted(scopes[name] & focus))
    # These earlier source clauses are pinned by check_predecessors.
    for test in (initial_tests(rows), advancement(scopes)):
        for record in test:
            print(*record)
    for left in ("BUIndependent", "BUFree", "BUAdvance", "BXqSupply", "BYuMeet", "BQtFace"):
        for right in ("BOThin", "BOFades", "BYzOne", "BYzAll", "BYzMarks", "BOTotal", "BEAfter", "BYqBoth", "BYqPay", "BYwAll", "BYwCross"):
            joint = frontier(scopes, left, right)
            print("Innermost", left, right, len(joint), *sorted(joint))
    records = {r[0]: r[1] for r in json.loads(gzip.decompress((SAVED / "kernel.json.gz").read_bytes()))[1]}
    rank_args, both_args = (records[NS+n] for n in ("byy_rank", "byy_together"))
    require(rank_args == both_args, "Different recorded inputs for ranking and the joint criterion")
    print("Identical recorded inputs for byy_rank and byy_together", *[a[0] for a in rank_args])
    rank_deps = points.lock.closure(rows, NS+"byy_rank")
    both_deps = points.lock.closure(rows, NS+"byy_together")
    require(rank_deps < both_deps, "The joint proof must use the rank criterion")
    print("Additional proof dependencies for the conjunction", len(both_deps-rank_deps))
    for label, deps in (("Rank", rank_deps), ("Together", both_deps)):
        print(label, "new definitions used", *sorted(n[len(NS):] for n in deps
              if n.startswith(NS+"BYy") and rows[n][1] == "definition"))
    for name, hypotheses in column_inputs(records, scopes):
        print("Column test hypotheses", name, hypotheses)
    candidates = list(joint_inputs(rows, records, scopes))
    # Include all statements reached via definitions. A direct-reference
    # filter would, for example, skip bu_general and bpf_chain.
    original = {n for n, deps in scopes.items() if joint_scope(deps)}
    mass = {n for n, deps in scopes.items() if mass_scope(deps)}
    joint = original | mass
    print("Rank and fading", len(original), "rank and mass or loss", len(mass),
          "both groups", len(original & mass))
    print("Rank and mass or loss without a fading mention", *sorted(mass - original))
    require({"byw_extract", "BYwFace"} <= mass - original, "Recheck the face extraction")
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
    for name in ("byv_span", "byv_extract", "byv_face", "byv_joint", "byw_tail", "byw_loss",
                 "byw_lift", "byw_fixed", "byw_support", "byw_all", "byw_core", "byw_face", "byw_extract", "byw_joint",
                 "byx_wide", "byx_rank", "byx_uniform", "byx_tail", "byx_joint",
                 "byy_match", "byy_rank", "byy_value", "byy_together", "byy_joint",
                 "byz_bound", "byz_square", "byz_direct", "byz_pick", "byz_uniform", "byz_tests",
                 "byz_marks", "byz_meet", "byz_joint", "byz_return"):
        for target in ("BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BOThin", "BOFades", "BUBSD"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    require("byy_together" in original and "byy_rank" not in original, "Recheck the combined test")
    print("The BYy rank test uses G at the prime endpoint, independent of the growth verdict.")
    print("byy_together tests the conjunction on that same marked row. It leaves both implications open.")
    require({"BYzJoint", "byz_meet", "byz_joint"} <= original and
            {"byz_tests", "byz_direct"}.isdisjoint(original), "Check the scope of the column statements")
    rules = restrictions()
    conclusions = joint_conclusions()
    for name, statement in bodies(set(conclusions), theorems=True).items():
        require(" ".join(statement.split()).endswith(conclusions[name]), "Changed comparison in " + name)
        selected.add(name)
        print("Conjunction review", name, conclusions[name])
    for name, definition in bodies(set(rules)).items():
        check_order(name, definition, rules[name])
    origins(rows, scopes)
    selected.update({"byq_pay", "byu_extract", "bv_forget", "bt_pick", "byu_supply",
                     "bxq_link", "bsp_earlier", "bu_interval", "bu_advance"})
    for kind, name, location, source in statements():
        if name in selected or name in rules or location.startswith(("bsd-exchange/", "bsd-cross-difference/", "bsd-column-pairs/")):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
