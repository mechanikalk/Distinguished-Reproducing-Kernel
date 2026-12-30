"""Trace joint restrictions and distinguish depth-specific from uniform conclusions.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import gzip
import json
import re

from check_layer_mass import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
from review_square_descent import (check_order, generated_references, joint_conclusions as earlier_conclusions,
                                   joint_scope, reduction_context, restrictions as earlier_restrictions,
                                   REDUCTIONS)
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


def target_references(rows):
    """Cross-check the kernel's direct references against the full source inventory."""
    sources = {NS+name: (kind, name, location, " ".join(stmt.split()))
               for kind, name, location, stmt in statements() if NS+name in rows}
    targets = ["BUBSD", "BUClaim", *REDUCTIONS, "BUAdvance", "BMvMeet", "BYpEmpty", "BXqSupply",
               "BCrFixed", "BViRead", "BGdRank", "BWsRun",
               "BQtFace", "BYuChoice", "BYuWindow", "BYuHit", "BYuInsert", "BYuMeet", "BYuRank",
               "BYvCore", "BYvJoint", "BYvFace", "BYvThree", "BYvGrid", "BYvReturnRun", "BInPass",
               "BYqTail", "BYqBoth", "BYqPay", "BYwAll", "BYwCross", "BYwRed", "BYwCore", "BYwFace", "BYwJoint"]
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
    """Preserve the predecessor's row and rank checks along with the mass and loss quantifiers."""
    return {
        **earlier_restrictions(),
        "BUFree": ("¬ C x ∧ ∀ y,", "BUSpan Q e o A B C x y → ¬ C y →",
                   "∃ z, BUSpan Q e o A B C y z ∧ ¬ C z ∧ ¬ BUSpan Q e o A B C z y"),
        "BUChain": ("∀ R", "SameRow Q i o → R i (fun _ => False)",
                    "BULive Q e o A B x → BUFree Q e o A B H x → R j (BUSpan Q e o A B H x)", "R s C"),
        "BUIndependent": ("∃ C, BUChain Q e o A B s C",),
        "BClLoss": ("BOTotal Q e o (BSmSize Q e o F) m a", "BSmSize Q e o (BOTotal Q e o F) m x",
                    "rc_count Q e o c ∧ IntrinsicSum Q x c a"),
        "BYqTail": ("∃ c,", "∃ d k g,", "∀ n y,", "Within Q e o c n", "BOScan Q e o (BSmSize Q e o G) o n y",
                    "∀ n y,", "Within Q e o d n", "BOTotal Q e o (BSmSize Q e o G) n y",
                    "am_mul Q e o n n z ∧ am_mul Q e o g y t ∧ Within Q e o z t"),
        "BYqBoth": ("∃ k b,", "∀ n a x c,", "Within Q e o b n → BClLoss Q e o F n a x c",
                    "am_mul Q e o n n z ∧ am_mul Q e o k c t ∧ Within Q e o z t"),
        "BYqPay": ("∃ k,", "∀ m,", "∃ b,", "∀ n a x c,", "Within Q e o b n → BClLoss Q e o F n a x c",
                   "am_mul Q e o k c u ∧ am_mul Q e o m x v", "Within Q e o z u ∧ Within Q e o v c"),
        "BXqSupply": ("∀ t, rc_count Q e o t → ¬ SameRow Q t o →",
                      "∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ BSpRed Q e o F p"),
        "BYwRed": ("∀ c, rc_count Q e o c → ∃ j a v y z u,",
                   "rpow_at Q e o p j a ∧ rpow_at Q e o b j v ∧ G a y",
                   "am_mul Q e o c v z ∧ IntrinsicSum Q y z u ∧ Smaller Q e o u o"),
        "BYwAll": ("∀ t, rc_count Q e o t → ¬ SameRow Q t o → BYqBoth Q e o (BSpRough Q e o t G)",),
        "BYwCross": ("∃ k,", "∀ m b l,", "∃ n r,", "Smaller Q e o b n ∧ IntrinsicSum Q n l r",
                     "∀ t a x c,", "Within Q e o n t → Within Q e o t r → BClLoss Q e o G t a x c",
                     "am_mul Q e o t t z ∧ am_mul Q e o k c u", "am_mul Q e o m x v ∧ am_mul Q e o k v y",
                     "Within Q e o y z ∧ Within Q e o z u ∧ Within Q e o v c"),
        "BYwCore": ("∀ A B h,", "BUMask Q e o A B h", "∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →",
                    "BYqTail Q e o G ∧", "∀ t,", "BYqTail Q e o (BSpRough Q e o t G)",
                    "BYqBoth Q e o (BSpRough Q e o t G) ↔", "¬ CountDvd Q e o p t ∧ BSpRed Q e o G p",
                    "G d x ∧ Smaller Q e o x o) ↔ BYqBoth Q e o G",
                    "BYwAll Q e o G ↔ BXqSupply Q e o (BUCoeff Q e o A B h)",
                    "∀ j, BOFades Q e o G j → BYwCross Q e o G ∧ BYqBoth Q e o G ∧ BYwAll Q e o G",
                    "BYwCross Q e o (BSpRough Q e o t G)",
                    "BOFades Q e o (BUCoeff Q e o A B h) i → BYqPay Q e o G",
                    "BYqPay Q e o (BSpRough Q e o t G)",
                    "∀ p b, CountPrime Q e o p → IntrinsicSum Q e e b →",
                    "(BSpRed Q e o (BUCoeff Q e o A B h) p ↔ BSpRed Q e o G p) ∧",
                    "(BSpRed Q e o G p ↔ BYwRed Q e o b p G)"),
        "BYwFace": ("∃ C F R S x y l k,", "BCuCorners Q e o A B i C F R",
                    "BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S",
                    "rpow_at Q e o q i l ∧ rpow_at Q e o q j k", "∀ t, rc_count Q e o t → ¬ SameRow Q t o →",
                    "∃ p, CountPrime Q e o p",
                    "¬ CountDvd Q e o p h ∧ ¬ CountDvd Q e o p t",
                    "BQtFace Q e o A B h j l k x C F G R S p ∧ BXqGrid Q e o A B h p",
                    "∀ a H, BORepeat Q e o (BUCoeff Q e o A B h) a H → BYwRed Q e o q p H ∧",
                    "BSpRed Q e o H p ∧ ∀ u,",
                    "¬ CountDvd Q e o p u → BYqBoth Q e o (BSpRough Q e o u H)"),
        "BYwJoint": ("∀ A B h,", "BUMask Q e o A B h", "∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →",
                     "∀ a H, BORepeat Q e o (BUCoeff Q e o A B h) a H → (BYwAll Q e o G ↔ BYwAll Q e o H)",
                     "BYqBoth Q e o G ↔ BYqBoth Q e o H",
                     "∀ t, rc_count Q e o t → ¬ SameRow Q t o →",
                     "BYqBoth Q e o (BSpRough Q e o t G) ↔ BYqBoth Q e o (BSpRough Q e o t H)",
                     "SameRow Q A o ∨ SameRow Q B o → BYwAll Q e o G",
                     "∀ a H k, BORepeat Q e o (BUCoeff Q e o A B h) a H →",
                     "BEAfter Q e o H e k → BYwAll Q e o G",
                     "∀ a, BOFades Q e o (BUCoeff Q e o A B h) a → BYwAll Q e o G",
                     "∀ q j, IntrinsicSum Q e e q → IntrinsicSum Q i e j →",
                     "BYwFace Q e o A B h q i j G ↔ BUIndependent Q e o A B j ∧ BYwAll Q e o G"),
    }


def joint_conclusions():
    return {
        **earlier_conclusions(),
        "byw_fixed": ("(hp : CountPrime Q e o p) (two : IntrinsicSum Q e e b) "
                      "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) : "
                      "(BSpRed Q e o (BUCoeff Q e o A B h) p ↔ BSpRed Q e o G p) ∧ "
                      "(BSpRed Q e o G p ↔ BYwRed Q e o b p G)"),
        "byw_face": "(ind : BUIndependent Q e o A B j) (loss : BYwAll Q e o G) : BYwFace Q e o A B h q i j G",
        "byw_extract": "(joint : BYwFace Q e o A B h q i j G) : BUIndependent Q e o A B j ∧ BYwAll Q e o G",
        "byw_cross": "(fade : BOFades Q e o G j) : BYwCross Q e o G",
        "byw_all": "BYwAll Q e o G ↔ BXqSupply Q e o (BUCoeff Q e o A B h)",
        "byw_loss": "(∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔ BYqBoth Q e o G",
    }


def mass_scope(tests):
    return bool(tests & {"BYqBoth", "BYqTail", "BYqPay", "BYwAll", "BYwCross"}
                and tests & {"BUIndependent", "BUFree", "BUAdvance"})


def origins(rows, scopes):
    """Keep proof edges separate from mentions in definitions and signatures."""
    rank = {"BUIndependent", "BUFree", "BUAdvance", "BUChain"}
    fades = {"BOFades", "BOThin"}
    for name in ("byw_tail", "byw_loss", "byw_support", "byw_all", "BYwAll", "BXqSupply",
                 "BYwRed", "byw_lift", "byw_fixed"):
        require(not scopes[name] & (rank | fades), "New rank or fading condition in " + name)
    for name in ("BYwCore", "byw_core", "byw_direct"):
        require(not scopes[name] & rank, "New rank condition in " + name)
    for name in ("BYwFace", "byw_extract"):
        require(not scopes[name] & fades, "New fading condition in " + name)
    for name, suppliers in {
        "byw_direct": ("polar_select", "byw_core"),
        "byw_core": ("byw_tail", "byw_support", "byw_loss", "byw_all", "byw_cross", "byq_pay"),
        "byw_support": ("byw_rough_loss", "bnp_power_pick"),
        "byw_lift_pair": ("bpy_full", "bv_power", "bwy_pay_exact"),
        "byw_lift_step": ("byw_lift_omit", "byw_lift_pair", "byw_lift_charge", "byw_lift_force"),
        "byw_lift": ("byw_lift_step",),
        "byw_keep": ("bu_omit",),
        "byw_base": ("byw_first", "byw_large", "byw_shift", "byw_turn"),
        "byw_fixed": ("byw_keep", "byw_gt_four", "byw_base", "byw_lift", "bsp_earlier", "byw_red"),
        "byw_all": ("bsp_earlier", "byw_fixed"),
        "byw_joint": ("byw_extract", "byw_face", "byw_axis", "byu_supply"),
        "byw_face": ("bu_advance", "bu_interval", "bqt_pair", "bv_join", "byw_keep", "bxq_grid"),
        "byw_extract": ("byu_extract",),
        "byu_extract": ("bt_pick", "bv_forget"),
    }.items():
        require(all(NS + d in rows[NS + name][3] for d in suppliers), "Recheck proof of " + name)
        print("Direct proof suppliers", name, *suppliers)
    require(NS + "bv_join" not in rows[NS + "byw_all"][3],
            "Recheck whether the exclusion in byw_all has changed")
    print("Both depths in BYwJoint use the same BXqSupply test on the initial coefficient.")
    print("At each fixed exclusion t, BYwJoint compares loss on that same cut of both layers.")
    print("BYwFace fixes the two cubes before t. It chooses p before every layer a H and every cut u.")
    print("BYwRed chooses the exponent after c. Both powers use that exponent.")
    print("byw_extract uses byu_extract on BQtFace to obtain independence via bv_forget.")
    print("BYwCore uses fading to obtain the interval and payment conclusions.")


def joint_inputs(rows, records, scopes):
    """Look through definition aliases in each proof's elaborated arguments.

    A test can occur under a negation or an implication. Print where it
    occurs and keep the complete statements for a polarity check.
    """
    interest = {"BUIndependent", "BUAdvance", "BUFree", "BUClaim", "BUStep", "BUBSD",
                "BOThin", "BOFades", "BQtFace", "BYvFace", "BEAfter", "BUChain", "BYwAll",
                "BYqTail", "BYqBoth", "BYqPay", "BYwCross", "BXqSupply", "BYwRed", "BYwFace"}
    for fullname, args in records.items():
        if not fullname.startswith(NS):
            continue
        name = fullname[len(NS):]
        tests = scopes[name] & interest
        if not (joint_scope(tests) or mass_scope(tests)):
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
             "BQtFace", "BEAfter", "BOThin", "BOFades", "BXqSupply", "BYuMeet", "BUBSD",
             "BYqBoth", "BYqPay", "BYqTail", "BYwCross", "BYwAll", "BUChain", "BClLoss", "BYwFace", "BYwRed", "BSpRed"}
    for name in ("BQtFace", "BYvCore", "BYvFace", "BYvJoint", "byv_span", "byv_extract", "byv_face",
                 "BYwCore", "BYwJoint", "byw_fixed", "byw_lift", "byw_tail", "byw_loss", "byw_support", "byw_all",
                 "byw_core", "BYwFace", "byw_face", "byw_extract", "byw_joint"):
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
                 "byw_lift", "byw_fixed", "byw_support", "byw_all", "byw_core", "byw_direct", "byw_face", "byw_extract", "byw_joint", "byw_return"):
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
    origins(rows, scopes)
    selected.update({"byq_pay", "byu_extract", "bv_forget", "bt_pick", "byu_supply",
                     "bxq_link", "bsp_earlier", "bu_interval", "bu_advance"})
    for kind, name, location, source in statements():
        if name in selected or name in rules or location.startswith(("bsd-square-descent/", "bsd-layer-mass/")):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
