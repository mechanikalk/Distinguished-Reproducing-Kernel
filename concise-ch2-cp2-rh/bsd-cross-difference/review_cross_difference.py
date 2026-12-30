"""Trace joint restrictions and distinguish depth-specific from uniform conclusions.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import gzip
import json
import re

from check_cross_difference import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
from review_exchange import (check_order, generated_references, joint_conclusions as earlier_conclusions,
                               joint_scope, reduction_context, restrictions as earlier_restrictions,
                               joint_inputs, mass_scope, REDUCTIONS, check_alternative, check_prefix_rank,
                               check_rank, dependency_path, frontier, index, measurements)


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
               "BMvPair", "BYdFlat", "BYdRecover"]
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


def restrictions():
    return {
        **earlier_restrictions(),
        "BMvPair": ("∃ j B h x y a G,", "BUFree Q e o o B (fun _ => False) x",
                    "¬ BUFree Q e o o B (fun _ => False) a", "BORepeat Q e o (BUCoeff Q e o o B h) e G",
                    "SameRow Q b c ∧ ¬ SameRow Q r v", "∀ n,", "∀ u, BMvRead",
                    "x y) G n u ↔ BMvRead", "a o) G n u"),
        "BYdFlat": ("BUFree Q e o o B (fun _ => False) x", "∀ t i,", "∃ F, BCuList Q e o o B i F ∧",
                    "BYdRecover Q e o o B h i F", "∀ u v, F u v →",
                    "BUSpan Q e o o B (fun _ => False) x u", "¬ BUFree Q e o o B (BUSpan Q e o o B (fun _ => False) x) u"),
        "BYdRecover": ("∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →", "BVOutside Q e o fun p =>",
                       "BYdSmall Q e o A B p j F G ↔ BOFades Q e o (BUCoeff Q e o A B h) j",
                       "BMvRead Q e o A B p j F G n v", "IntrinsicSum Q v z u ↔ SameRow Q l i"),
        "BYyHit": ("∃ a b,", "BMvRead Q e o A B p k (fun _ _ => False) G p a",
                   "BMvRead Q e o A B p k F G p b", "IntrinsicSum Q b k a"),
        "BYyFit": ("∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧", "BYyHit Q e o A B p k F G"),
        "BYySub": ("BVPick Q e o A B i T I ∧", "∀ z, T z → C z",
                   "∃ x y, ∀ a b, I a b → BVInsert Q F x y a b"),
        "BYyChecks": ("∀ T U I J,", "BYySub Q e o A B i C F T I →", "BYySub Q e o A B j D R U J →",
                      "BYyFit Q e o A B h k (fun x y => I x y ∨ J x y) G"),
        "BYyChange": ("∃ u v,", "BMvRead Q e o A B p k F G n u", "BOTotal Q e o H n v", "IntrinsicSum Q v δ u"),
        "BYyCopies": ("∀ n δ,", "BYyChange Q e o A B p k F G H n δ ↔",
                      "∃ y, BKAt Q e o G n p y ∧ am_mul Q e o q y δ"),
        "BYyBounded": ("∃ b c,", "∀ n δ,", "Within Q e o b n → R n δ → Box Q e o δ c"),
        "BYySmall": ("∀ m,", "∃ b,", "∀ n δ y z,", "Within Q e o b n →", "R n δ →",
                     "am_mul Q e o m δ y → am_mul Q e o n n z → Box Q e o y z"),
        "BYyFour": ("∀ n a b c d t y m,", "BYyChange Q e o A B p k (fun _ _ => False) G H n a",
                    "BYyChange Q e o A B p k F G H n b", "BYyChange Q e o A B p k R G H n c",
                    "BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H n d",
                    "IntrinsicSum Q b c t → BKAt Q e o G n p y → am_mul Q e o q y m →",
                    "SameRow Q a t ∧ SameRow Q d m"),
        "BYyCore": ("∀ i j k G,", "IntrinsicSum Q i j k → BORepeat Q e o (BUCoeff Q e o A B h) k G →",
                    "BUIndependent Q e o A B k ↔", "∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R",
                    "BYyChecks Q e o A B h i j k G C D F R", "∀ z, D z → ¬ C z",
                    "BYyFit Q e o A B h k (fun x y => F x y ∨ R x y) G ↔ ∀ x y, F x y → ¬ R x y"),
        "BYyJoint": ("∀ i j k F R,", "∃ q J,", "J x y ↔ F x y ∧ R x y", "BVOutside Q e o",
                     "∀ G g H, BORepeat Q e o (BUCoeff Q e o A B h) k G → am_mul Q e o p h g →",
                     "BORepeat Q e o (BUCoeff Q e o A B g) k H →",
                     "BYyCopies Q e o A B p k (fun _ _ => False) G H k",
                     "BYyCopies Q e o A B p k F G H j", "BYyCopies Q e o A B p k R G H i",
                     "BYyCopies Q e o A B p k (fun x y => F x y ∨ R x y) G H q", "BYyFour Q e o A B p k F R G H q",
                     "∀ k G, BORepeat Q e o (BUCoeff Q e o A B h) k G →", "BVOutside Q e o",
                     "∀ F c r, BARead Q e o A B p F c r →", "BYySmall Q e o (BMvRead Q e o A B p k F G) ↔",
                     "¬ BYyBounded Q e o (BMvRead Q e o A B p k F G)",
                     "¬ BYyHit Q e o A B p k (fun x y => F x y ∨ F x y) G",
                     "(BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔",
                     "∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →",
                     "∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧",
                     "BYyHit Q e o A B p k (fun x y => I x y ∨ J x y) G ∧",
                     "BYySmall Q e o (BMvRead Q e o A B p k (fun x y => I x y ∨ J x y) G)",
                     "∀ p g H,", "∃ m,", "G H p δ ↔ SameRow Q δ m",
                     "G ↔ BYyBounded Q e o (BYyChange", "G ∨ BOFades Q e o (BUCoeff Q e o A B h) k",
                     "G n u → BOTotal Q e o H n v → SameRow Q u v"),
    }


def joint_conclusions():
    return {
        **earlier_conclusions(),
        "byy_local": "BYyHit Q e o A B p k F G ↔ IntrinsicSum Q c k a",
        "byy_checks": "BYyChecks Q e o A B h i j k G C H' F R ↔ ∀ z, H' z → ¬ C z",
        "byy_rank": "BUIndependent Q e o A B k ↔ ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧ BYyChecks Q e o A B h i j k G C D F R",
        "byy_together": "(BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔ ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧ ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J → ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BYyHit Q e o A B p k (fun x y => I x y ∨ J x y) G ∧ BYySmall Q e o (BMvRead Q e o A B p k (fun x y => I x y ∨ J x y) G)",
        "byy_value": "(hit : BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G) : "
                     "BYySmall Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G) ↔ "
                     "BOFades Q e o (BUCoeff Q e o A B h) k",
    }


def origins(rows, scopes):
    for n in ("BYxMeet", "BYxClear", "BYxUniform", "BYyHit", "BYyFit"):
        require(not scopes[n] & {"BUPoint", "BUIndependent", "BUFree", "BOFades", "BOThin"},
                "Tests embedded in " + n)
    for name, deps in DIRECT.items():
        for dep in deps:
            require(qualified(dep) in rows[NS+name][3], "Check supplier " + dep)
        print("Direct proof suppliers", name, *deps)
    print("BMvPair gives opposite individual freedom verdicts with identical signed readings at every endpoint.")
    print("BYdFlat puts arbitrarily many marks in one span. BYdRecover counts marks across every depth.")
    print("The common witness in byx_tail lies in both bounded line readings.")
    print("The pair supplying byx_rank rules out exactly such a witness in every box.")
    print("One prime cutoff for the overlap test cannot be inferred from prime-dependent cutoffs.")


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
             "BYqBoth", "BYqPay", "BYqTail", "BYwCross", "BYwAll", "BUChain", "BClLoss", "BYwFace", "BYwRed", "BSpRed"}
    for name in ("BQtFace", "BYvCore", "BYvFace", "BYvJoint", "byv_span", "byv_extract", "byv_face",
                 "BYwCore", "BYwJoint", "byw_fixed", "byw_lift", "byw_tail", "byw_loss", "byw_support", "byw_all",
                 "byw_core", "BYwFace", "byw_face", "byw_extract", "byw_joint",
                 "byx_rank", "byx_uniform", "byx_tail", "BYxJoint"):
        print("Expanded statement", name, *sorted(scopes[name] & focus))
    # These earlier source clauses are pinned by check_predecessors.
    for test in (initial_tests(rows), advancement(scopes)):
        for record in test:
            print(*record)
    for left in ("BUIndependent", "BUFree", "BUAdvance", "BXqSupply", "BYuMeet", "BQtFace"):
        for right in ("BOThin", "BOFades", "BOTotal", "BEAfter", "BYqBoth", "BYqPay", "BYwAll", "BYwCross"):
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
    for name, deps in DIRECT.items():
        require(all(qualified(d) in rows[NS+name][3] for d in deps), "Missing supplier for " + name)
    for name in ("byv_span", "byv_extract", "byv_face", "byv_joint", "byw_tail", "byw_loss",
                 "byw_lift", "byw_fixed", "byw_support", "byw_all", "byw_core", "byw_face", "byw_extract", "byw_joint",
                 "byx_wide", "byx_rank", "byx_uniform", "byx_tail", "byx_joint",
                 "byy_direct", "byy_match", "byy_rank", "byy_value", "byy_together", "byy_joint", "byy_return"):
        for target in ("BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BOThin", "BOFades", "BUBSD"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    require("byy_together" in original and "byy_rank" not in original, "Recheck the combined test")
    print("The BYy rank test uses G at the prime endpoint, independent of the growth verdict.")
    print("byy_together tests the conjunction on that same marked row. It leaves both implications open.")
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
        if name in selected or name in rules or location.startswith(("bsd-exchange/", "bsd-cross-difference/")):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
