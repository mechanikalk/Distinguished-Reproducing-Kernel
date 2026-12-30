"""Check which constraints really occur in the joint interval proof.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_joint_window import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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
    """Check actual witness scopes independently of dependency membership."""
    expected = {
        "BYhHit": """∃ n u v s x, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
            BOTotal Q e o G n u ∧ BOTotal Q e o (BSmSize Q e o G) n v ∧ am_mul Q e o n n s ∧
            am_mul Q e o m u x ∧ Box Q e o x v ∧ Box Q e o x s""",
        "BYhWindow": """∀ m b l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b → rc_count Q e o l →
            ∃ n r, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧ IntrinsicSum Q n l r ∧
            ∀ x u v s y, rc_count Q e o x → Within Q e o n x → Within Q e o x r →
            BOTotal Q e o G x u → BOTotal Q e o (BSmSize Q e o G) x v →
            am_mul Q e o x x s → am_mul Q e o m u y → Box Q e o y v ∧ Box Q e o y s""",
        "BYhSample": """∀ d, rc_count Q e o d → ∃ n u s t, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
            Within Q e o d n ∧ BOTotal Q e o H n u ∧ am_mul Q e o n n s ∧
            am_mul Q e o k s t ∧ Box Q e o u t""",
        "BYhTogether": """∀ m b l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b → rc_count Q e o l →
            ∃ n r, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧ IntrinsicSum Q n l r ∧
            ∀ x u v s y t a, rc_count Q e o x → Within Q e o n x → Within Q e o x r →
            BOTotal Q e o G x u → BOTotal Q e o (BSmSize Q e o G) x v →
            am_mul Q e o x x s → am_mul Q e o m u y → BOTotal Q e o H x t → am_mul Q e o m t a →
            Box Q e o y v ∧ Box Q e o y s ∧ Box Q e o a s""",
        "BYhPulse": """∀ b, rc_count Q e o b →
            ∃ a d p h v, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o b a ∧
            IntrinsicSum Q a a d ∧ am_mul Q e o d d p ∧ am_mul Q e o σ p h ∧ IntrinsicSum Q h h v ∧
            ∀ i u y, rc_count Q e o i → Within Q e o a i → BOTotal Q e o F i u →
            am_mul Q e o z u y → E₀ ∨ Within Q e o v y""",
    }
    if name in expected:
        require(statement.partition(":=")[2].split() == expected[name].split(), "Changed order in " + name)
    end = {
        "byh_orient": """(hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hb : rc_count Q e o b) :
            ∃ p, (SameRow Q p e ∨ IntrinsicSum Q p e o) ∧
            ∀ j H, Smaller Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
            BYfRise Q e o H p (BYhHit Q e o G m b)""",
        "byh_sides": """(test : ∀ p, (SameRow Q p e ∨ IntrinsicSum Q p e o) →
            ∃ j H k, Smaller Q e o i j ∧ BORepeat Q e o (BUCoeff Q e o A B h) j H ∧
            rc_count Q e o k ∧ ∀ d, rc_count Q e o d →
            ∃ n u y s t, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o d n ∧
            BOTotal Q e o H n u ∧ am_mul Q e o p u y ∧ am_mul Q e o n n s ∧
            am_mul Q e o k s t ∧ Within Q e o y t) : BYhWindow Q e o G""",
        "byh_sample": """(ij : Smaller Q e o i j) (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
            (hk : rc_count Q e o k) (bounded : BYhSample Q e o H k) : BYhWindow Q e o G""",
        "byh_down": """(ij : Within Q e o i j) (fade : BOFades Q e o (BUCoeff Q e o A B h) j) :
            BYhWindow Q e o G""",
        "byh_together": """(ij : Within Q e o i j) (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
            (fade : BOFades Q e o (BUCoeff Q e o A B h) j) : BYhTogether Q e o G H""",
    }
    if name in end:
        start = f"""theorem {name} (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
            (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) """
        require(statement.split() == (start + end[name]).split(), "Changed inputs or outputs in " + name)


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
    for left in ("BYhHit", "BYhSample", "BYhWindow", "BYhTogether", "BUIndependent"):
        for right in ("BOTotal", "BYfRise", "BOThin", "BOFades", "BUIndependent"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
    for name in ("BYhWindow", "BYhCore", "byh_push", "byh_pulse", "byh_orient", "byh_sides",
                 "byh_direct", "byh_together", "byh_return"):
        for target in ("BUIndependent", "BSmSize", "BUFree", "BVLeft", "BVPick", "BOThin", "BOFades",
                       "BYhHit", "BYhWindow", "byh_sign", "byh_shift", "bk_transfer", "byf_small",
                       "byf_tail", "bcv_first", "byb_sign_jump", "byc_alternative"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    for name, suppliers in sorted(DIRECT.items()):
        for helper in suppliers:
            require(qualified(helper) in rows[NS+name][3], "Missing proof dependency " + helper)
            print(name, "uses", helper)
    print("\nNew statements and definitions")
    for kind, name, file, source in statements():
        if not file.startswith("bsd-joint-window/"):
            continue
        check_order(name, source)
        print(file, kind, name)
        print(source)
    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
