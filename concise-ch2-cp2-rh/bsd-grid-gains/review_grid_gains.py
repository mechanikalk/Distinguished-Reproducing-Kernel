"""Check which constraints really occur in the new size criterion.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_grid_gains import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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
    """Track which witnesses remain fixed across the quantifiers."""
    expected = {
        "BYgDemo": """∃ n B h x y a d t z, IntrinsicSum Q e e n ∧ hs_cube Q e o n B ∧
            Whole Q e o B ∧ BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧
            am_mul Q e o n n d ∧ IntrinsicSum Q x n t ∧ am_mul Q e o d t e ∧
            IntrinsicSum Q n a o ∧ BUPoint Q e o o B x y ∧ BUPoint Q e o o B a o ∧
            ∀ k l, rc_count Q e o k → IntrinsicSum Q k e l →
              BYgLate Q e o f K L o B h (fun r c H =>
                BYgOne Q e o (fun _ => False) x r c H ∧ BYgOne Q e o (fun _ => False) a r c H ∧
                BYgPair Q e o (fun _ => False) x z k l r c H ∧
                ∀ u, ¬ BYgPair Q e o (fun _ => False) a u e e r c H)""",
        "BYgGain": """∀ n d, rc_count Q e o n → Within Q e o n c → IntrinsicSum Q n k d →
            BYgPack Q e o r H C n → BYgPack Q e o r H J d""",
        "BYgGrid": """CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ am_mul Q e o p p m ∧
            BHwMax Q e o A B p r ∧ rc_count Q e o c ∧ ∃ v t, BGdJump Q e o (BOTotal Q e o G) p v ∧
            IntrinsicSum Q p i t ∧ IntrinsicSum Q c v t""",
        "BYgOften": """∀ b, rc_count Q e o b → ∃ p m r c, Within Q e o b r ∧
            BYgGrid Q e o A B h i G p m r c ∧ W₀ r c (BYePoint Q e o p m (BBHit Q e o f K L A B p))""",
        "BYgStep": """BYgOften Q e o f K L A B h i G (BYgOne Q e o C x) ∧
            ∀ y, BYgOften Q e o f K L A B h i G (fun r c H =>
              BZkRead Q e o r (fun a => C a ∨ SameRow Q x a) H y ∧ BYgOne Q e o C y r c H) →
                ∃ z, BYgOften Q e o f K L A B h i G (BYgPair Q e o C y z e e)""",
        "BYgPair": """BZkRead Q e o r (fun a => C a ∨ SameRow Q y a) H z ∧
            BYgGain Q e o r c k H C (fun a => C a ∨ SameRow Q z a) ∧
            BYgGain Q e o r c l H (fun a => C a ∨ SameRow Q z a) (fun a => C a ∨ SameRow Q y a)""",
        "BYgLate": """∀ b, rc_count Q e o b →
            BVOutside Q e o (fun p => ∃ m r c, Within Q e o b r ∧
              (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BYgGrid Q e o A B h i G p m r c) ∧
              W₀ r c (BYePoint Q e o p m (BBHit Q e o f K L A B p)))""",
    }
    if name in expected:
        require(statement.partition(":=")[2].split() == expected[name].split(), "Changed order in " + name)
    if name in {"byg_fixed", "byg_transfer", "byg_plain"}:
        start = f"""theorem {name} (w : rw_marked Q e o f M D P)
            (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
            (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
            (mask : BUMask Q e o A B h)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) """
        grid = "(grid : BYgGrid Q e o A B h i G p m r c) "
        other = "(other : BORepeat Q e o (BUCoeff Q e o A B h) j H) "
        end = {
            "byg_fixed": grid + other + ": BYgGrid Q e o A B h j H p m r c",
            "byg_plain": grid + """: BYgGain Q e o r c k (BYePoint Q e o p m (BBHit Q e o f K L A B p)) C H' ↔
                ∀ n d, rc_count Q e o n → IntrinsicSum Q n k d →
                  BYgPack Q e o r (BUPoint Q e o A B) C n → BYgPack Q e o r (BUPoint Q e o A B) H' d""",
            "byg_transfer": other + """(test : X → X → (X → X → Prop) → Prop) :
                BYgOften Q e o f K L A B h i G test ↔ BYgOften Q e o f K L A B h j H test""",
        }
        require(statement.split() == (start + end[name]).split(), "Changed tests or grids in " + name)
    if name == "byg_rank":
        require(statement.split() == """theorem byg_rank (w : rw_marked Q e o f M D P)
            (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
            (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
            (hA : Whole Q e o A) (hB : Whole Q e o B)
            (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
            (∃ C, BYgChain Q e o f K L A B h i G n C) ↔ BUIndependent Q e o A B n""".split(),
            "Changed length, layer or assumptions in byg_rank")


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
    for left in ("BYgGrid", "BYgPack", "BYgOften", "BYgPair", "BYgStep", "BYgChain", "BUIndependent"):
        for right in ("BOTotal", "BUFree", "BOThin", "BOFades", "BUIndependent"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
    for name in ("BYgStep", "BYgChain", "byg_rigid", "byg_force", "byg_scale", "byg_rank",
                 "byg_fixed", "byg_transfer", "byg_plain", "byg_demo", "byg_direct"):
        for target in ("BUPoint", "BVLeft", "BVPick", "BZkRead", "BGdJump", "BUFree", "BOThin", "BOFades"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    for name, suppliers in sorted(DIRECT.items()):
        for helper in suppliers:
            require(qualified(helper) in rows[NS+name][3], "Missing proof dependency " + helper)
            print(name, "uses", helper)
    print("\nNew statements and definitions")
    for kind, name, file, source in statements():
        if not file.startswith("bsd-grid-gains/"):
            continue
        check_order(name, source)
        print(file, kind, name)
        print(source)
    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
