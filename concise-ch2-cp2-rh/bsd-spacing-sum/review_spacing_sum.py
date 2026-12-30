"""Check which constraints really occur in the proof about doubling spacings.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_spacing_sum import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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



def check_order(name, statement):
    """Check scopes and matched names in addition to checking kernel dependencies."""
    expected = {
        "BYiRun": """∀ R : X → X → Prop, R o o →
            (∀ d a b m x y, R d a → IntrinsicSum Q d d b → Within Q e o b m →
            BYiPick Q e o F n h k m x → IntrinsicSum Q a x y → R m y) → R s z""",
        "BYiPick": """rc_count Q e o s ∧ ¬ SameRow Q s o ∧ ¬ SameRow Q s e ∧ Within Q e o s n ∧ BSpAvoid Q e o h s ∧
            ∃ v x, BKAt Q e o F n s v ∧ am_mul Q e o k v x ∧ rc_count Q e o x ∧ ¬ SameRow Q x o ∧
            am_mul Q e o s x z ∧
            ∃ i a u y b, rc_count Q e o i ∧ ¬ SameRow Q i o ∧
            am_mul Q e o s i a ∧ Within Q e o a n ∧ BOTotal Q e o F i u ∧
            am_mul Q e o k u y ∧ rc_count Q e o y ∧ ¬ SameRow Q y o ∧
            am_mul Q e o s y b ∧ Within Q e o x b ∧
            (∃ q r, CountDivision Q e o s n q r ∧ (SameRow Q i q ∨ IntrinsicSum Q i e q))""",
        "BYiFinite": """∀ h, rc_count Q e o h → ¬ SameRow Q h o → BACovers Q e o l h →
            ∀ m n u s k j x g a z y, rc_count Q e o m → rc_count Q e o n → ¬ SameRow Q n o →
            BOTotal Q e o F n u → am_mul Q e o n n s →
            (SameRow Q k m ∨ IntrinsicSum Q k m o) → IntrinsicSum Q k j o →
            am_mul Q e o k u x → Smaller Q e o s x → am_mul Q e o r s g →
            IntrinsicSum Q m m a →
            BOTotal Q e o (BDsPass Q e o (BSpRough Q e o h (BAOnes Q e)) F) n z →
            am_mul Q e o a z y → Box Q e o y s →
            ∃ p A, BYiRun Q e o F n h j p A ∧ Smaller Q e o g A""",
        "BYiLate": """∀ m d, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o d → ¬ SameRow Q d o →
            ∃ b, rc_count Q e o b ∧ ∀ n u x s g, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
            BOTotal Q e o F n u → am_mul Q e o m u x → am_mul Q e o n n s → am_mul Q e o r s g →
            Box Q e o x s ∨
            ∃ k j y, (SameRow Q k m ∨ IntrinsicSum Q k m o) ∧ IntrinsicSum Q k j o ∧
            am_mul Q e o k u y ∧ Smaller Q e o s y ∧
            ∀ h v t, rc_count Q e o h → ¬ SameRow Q h o → BACovers Q e o l h →
            BOScan Q e o (BSpRough Q e o h (BAOnes Q e)) o h v →
            am_mul Q e o v d t → Within Q e o h t →
            ∃ p A, BYiRun Q e o F n h j p A ∧ Smaller Q e o g A""",
        "BYiBound": """∀ m, rc_count Q e o m → ¬ SameRow Q m o →
            ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
            ∀ l, rc_count Q e o l → ∃ d b, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ rc_count Q e o b ∧
            ∀ n s g j, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
            am_mul Q e o n n s → am_mul Q e o r s g → (SameRow Q j m ∨ IntrinsicSum Q j m o) →
            ∃ h v t, rc_count Q e o h ∧ ¬ SameRow Q h o ∧ BACovers Q e o l h ∧
            BOScan Q e o (BSpRough Q e o h (BAOnes Q e)) o h v ∧
            am_mul Q e o v d t ∧ Within Q e o h t ∧
            ∀ p A, BYiRun Q e o F n h j p A → Within Q e o A g""",
        "BYiCore": """∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
            ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
            ∀ r d, rc_count Q e o r → ¬ SameRow Q r o → rc_count Q e o d →
            ∃ l, rc_count Q e o l ∧ Within Q e o d l ∧ BYiFinite Q e o G r l""",
    }
    if name in expected:
        require(statement.partition(":=")[2].split() == expected[name].split(), "Changed order in " + name)
    joint = """theorem byi_joint (w : rw_marked Q e o f M D P)
        (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
        (nh : ¬ SameRow Q h o) (chain : BUChain Q e o A B i C) :
        ∃ F G, BVPick Q e o A B i C F ∧ BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
        ∀ r d, rc_count Q e o r → ¬ SameRow Q r o → rc_count Q e o d →
        ∃ l, rc_count Q e o l ∧ Within Q e o d l ∧ BYiFinite Q e o G r l ∧
        (∀ t s p, BACovers Q e o l t → BSpAvoid Q e o t s → CountPrime Q e o p → CountDvd Q e o p s →
        ¬ CountDvd Q e o p h ∧ BPySteps Q e o A B h p i C F G ∧
        BXqGrid Q e o A B h p ∧ BXqLink Q e o (BUCoeff Q e o A B h) i p) ∧
        ∀ j, IntrinsicSum Q i e j → BOFades Q e o (BUCoeff Q e o A B h) j →
        BYiLate Q e o G r l ∧
        ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BACovers Q e o l t ∧ BYiFixed Q e o G r t"""
    if name == "byi_joint":
        require(statement.split() == joint.split(), "Changed joint chain or row")
    if name == "byi_down":
        require(statement.split() == """theorem byi_down (w : rw_marked Q e o f M D P)
            (data : BOData Q e o F) (thin : BOThin Q e o (BODiv Q e o F))
            (bound : BYiBound Q e o F) : BOThin Q e o F""".split(), "Changed descent inputs")


def target_references(rows):
    """Pair every direct kernel reference in a type or definition with its source."""
    declarations = list(statements())
    for target in ("BUBSD", "BUClaim", "BUStep"):
        kernel = {name for name, row in rows.items()
                  if NS+target in row[3 if row[1] == "definition" else 4]}
        source = [(kind, name, location, " ".join(stmt.split()))
                  for kind, name, location, stmt in declarations
                  if name != target and re.search(r"\b"+target+r"\b", stmt)]
        require(kernel == {NS+entry[1] for entry in source} and len(source) == len(kernel),
                "Unmatched kernel references to " + target)
        yield target, source


def inspect():
    rows = index(SAVED)
    anchor = points.lock.closure(rows, points.lock.ANCHOR)
    core = points.lock.closure(rows, CORE_ENTRY)
    aggregate = points.lock.closure(rows, ENTRY)
    require(anchor < core < aggregate, "Incorrect closure")
    for label, deps in (("Datum", anchor), ("Direct", core), ("Combined", aggregate)):
        print(label, len(deps), "declarations,", sum(rows[n][1] == "theorem" for n in deps), "theorems")
    for label, group in same_row_mentions().items():
        print(label, len(group), *sorted(group))
    scopes = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    # A proof may project just one clause of a larger result. Track the
    # expanded statement separately to avoid attributing every premise to it.
    focus = set(("BOThin BOFades BUFree BUIndependent BUChain BUAdvance BUBSD "
                 "BUClaim BUStep BYiBound BPySteps BVPick BYiRun").split())
    print("Expanded statements only, restricted to the named tests")
    for name in ("bu_step", "byg_fixed", "bsm_advance", "bmv_meet", "byi_direct", "byi_late",
                 "byi_down", "byi_layer", "byi_joint", "byi_return"):
        print("statement", name, *sorted(focus & scopes[name]))
    for target, matches in target_references(rows):
        print(target, "direct references in statements and definitions", len(matches))
        for kind, name, location, statement in matches:
            # Print the actual surrounding clause, including the negative
            # occurrence in BDsLayer and the restriction in bxz_restrict.
            offset = statement.index(target + " Q e o")
            print(location, kind, name, statement[max(0, offset-64):offset+100])
    for left in ("BYiPick", "BYiRun", "BYiFinite", "BYiLate", "BYiBound", "BUIndependent"):
        for right in ("BOTotal", "BYiRun", "BOThin", "BOFades", "BUIndependent"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
    for name in ("BYiRun", "BYiBound", "BYiCore", "byi_pair", "byi_force", "byi_direct", "byi_late",
                 "byi_down", "byi_layer", "byi_joint", "byi_return"):
        for target in ("BUIndependent", "BPySteps", "BUFree", "BUChain", "BUAdvance", "BYiBound",
                       "BVLeft", "BVPick", "BOThin", "BOFades",
                       "BYiRun", "BYiPick", "byi_peak", "byi_extend", "byi_pair", "bds_split",
                       "bk_interpolate", "bxd_all", "byf_far", "byi_filter", "byi_down"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    for name, suppliers in sorted(DIRECT.items()):
        for helper in suppliers:
            require(qualified(helper) in rows[NS+name][3], "Missing proof dependency " + helper)
            print(name, "uses", helper)
    print("\nNew statements and definitions")
    for kind, name, file, source in statements():
        if not file.startswith("bsd-spacing-sum/"):
            continue
        check_order(name, source)
        print(file, kind, name)
        print(source)
    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
