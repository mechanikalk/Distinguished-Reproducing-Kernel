"""Review the same cofactor row and the original outer primes at every depth.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_common_primes import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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



# Check binder order, the single shared complement and equality on the same row.
EXPECTED = {
    "BYmMass": """def BYmMass (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n r s v : X) : Prop :=
          BOScan Q e o (BSmSize Q e o (BLAt Q e o G
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o s v""",
    "bym_split": """theorem bym_split (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
            (hn : rc_count Q e o n) (hr : rc_count Q e o r) (hs : rc_count Q e o s)
            (rs : Within Q e o r s) (sn : Within Q e o s n) (all : BYmMass Q e o G n r n v) :
            ∃ x y, BYmMass Q e o G n r s x ∧ BYmMass Q e o G n s n y ∧ IntrinsicSum Q x y v""",
    "BYmBase": """def BYmBase (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n r v : X) : Prop :=
          ∃ s b, BOTotal Q e o (BFsKeep Q o
              (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) G) n s ∧
            BOScan Q e o (BLAt Q e o G (BFsKeep Q o
              (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) F) n) o n b ∧
            IntrinsicSum Q s b v""",
    "BYmError": """def BYmError (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (i n t : X) : Prop :=
          ∃ r v l, BYlCut Q e o n r ∧ BYmMass Q e o G n r n v ∧ am_mul Q e o i v l ∧ Box Q e o t l""",
    "bym_control": """theorem bym_control (w : rw_marked Q e o f M D P)
            (hi : rc_count Q e o i) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
            ∃ b, rc_count Q e o b ∧ ∀ G, BOData Q e o G →
              ∀ n m k j t, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
                rc_count Q e o m → rc_count Q e o k → am_mul Q e o p m j →
                (∀ d u, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d n →
                  BOTotal Q e o G d u → BEBox Q e o m k d u) →
                BYmError Q e o G i n t → BEBox Q e o j k n t""",
    "BYmCore": """def BYmCore (Q : X → X → Prop) (e o : X) : Prop :=
          (∀ a, rc_count Q e o a → ¬ SameRow Q a o → ∃ b, rc_count Q e o b ∧ BYmGain Q e o a b) ∧
          (∀ G, BOData Q e o G → ∀ i, rc_count Q e o i →
            (BOThin Q e o G ↔ BYmEvery Q e o G i) ∧
            ∀ m p j b, rc_count Q e o m → IntrinsicSum Q e e p → am_mul Q e o p m j →
              rc_count Q e o b → BYmFit Q e o G i j b →
              ∃ d, rc_count Q e o d ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
                Within Q e o d n → BOTotal Q e o G n x →
                BEBox Q e o m e n x ∧
                ∀ v t, BYmError Q e o G i n t → IntrinsicSum Q v t x → BEBox Q e o m e n v) ∧
          ∀ F, BOData Q e o F → F e e → ∀ i G, BORepeat Q e o F i G → BBFactors Q e o G →
            (BOThin Q e o G ↔ BYmPass Q e o F G) ∧
            ∀ n r, rc_count Q e o n → BYlCut Q e o n r →
              (∃ v, BYmRead Q e o F G n r v) ∧ ∀ v, BYmRead Q e o F G n r v →
                ∃ u t, BYlPart Q e o G n r u ∧ am_mul Q e o i u t ∧ BYmError Q e o G i n t ∧
                  ∀ x, BOTotal Q e o G n x → IntrinsicSum Q v t x""",
    "BYmEvery": """def BYmEvery (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (i : X) : Prop :=
          ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ d, rc_count Q e o d ∧
            ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o d n → BOTotal Q e o G n x →
              ∀ v t, BYmError Q e o G i n t → IntrinsicSum Q v t x → BEBox Q e o m e n v""",
    "BYmGain": """def BYmGain (Q : X → X → Prop) (e o a b : X) : Prop :=
          ∀ G, BOData Q e o G →
            ∀ n r m k j v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlCut Q e o n r →
              rc_count Q e o m → rc_count Q e o k → am_mul Q e o a m j →
              (∀ d u, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d n →
                BOTotal Q e o G d u → BEBox Q e o m k d u) →
              BYmMass Q e o G n r n v → BEBox Q e o j k n v""",
    "bym_gain": """theorem bym_gain (w : rw_marked Q e o f M D P)
            (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
            ∃ b, rc_count Q e o b ∧ BYmGain Q e o a b""",
    "BYmJoint": """def BYmJoint (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
            (A B h i : X) (G : X → X → Prop) : Prop :=
          (BUIndependent Q e o A B i ↔ BYmMarks Q e o f K L A B h G) ∧
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYmPass Q e o (BUCoeff Q e o A B h) G) ∧
          (BYmPass Q e o (BUCoeff Q e o A B h) G ↔ BYmEvery Q e o G i) ∧
          ∀ n r, rc_count Q e o n → BYlCut Q e o n r →
            (∃ v, BYmRead Q e o (BUCoeff Q e o A B h) G n r v) ∧
            ∀ v, BYmRead Q e o (BUCoeff Q e o A B h) G n r v →
              ∃ u t, BYlPart Q e o G n r u ∧ am_mul Q e o i u t ∧ BYmError Q e o G i n t ∧
                ∀ x, BOTotal Q e o G n x → IntrinsicSum Q v t x""",
    "bym_limit": """theorem bym_limit (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
            (hi : rc_count Q e o i) (hm : rc_count Q e o m)
            (two : IntrinsicSum Q e e p) (pm : am_mul Q e o p m j)
            (hb : rc_count Q e o b) (late : BYmFit Q e o G i j b) :
            ∃ d, rc_count Q e o d ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
              Within Q e o d n → BOTotal Q e o G n x →
              BEBox Q e o m e n x ∧
              ∀ v t, BYmError Q e o G i n t → IntrinsicSum Q v t x → BEBox Q e o m e n v""",
    "BYmMarks": """def BYmMarks (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
            (A B h : X) (G : X → X → Prop) : Prop :=
          ∃ t d C H b, IntrinsicSum Q e e t ∧ G t d ∧ rc_count Q e o b ∧
            ∀ n r, rc_count Q e o n → Within Q e o b n → BYlCut Q e o n r →
              Within Q e o t r ∧
              ∀ p a, CountPrime Q e o p → ¬ Within Q e o p r → Within Q e o p n →
                BUCoeff Q e o A B h p a →
                ¬ CountDvd Q e o p h ∧
                ∃ m y s v, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                  CountRead Q e o (BVLeft Q e o A B p H) m y s ∧
                  IntrinsicSum Q a d v ∧ IntrinsicSum Q v y p""",
    "bym_marks": """theorem bym_marks (w : rw_marked Q e o f M D P)
            (sol : rax_solution Q e K L) (ee : Q e e)
            (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
            (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
            (hA : Whole Q e o A) (hB : Whole Q e o B)
            (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
            BUIndependent Q e o A B i ↔ BYmMarks Q e o f K L A B h G""",
    "BYmPass": """def BYmPass (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) : Prop :=
          ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
            ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
              ∃ r v, BYlCut Q e o n r ∧ BYmRead Q e o F G n r v ∧ BEBox Q e o m e n v""",
    "bym_restore": """theorem bym_restore (w : rw_marked Q e o f M D P)
            (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
            (fac : BBFactors Q e o G) (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
            (∃ v, BYmRead Q e o F G n r v) ∧ ∀ v, BYmRead Q e o F G n r v →
              ∃ u t, BYlPart Q e o G n r u ∧ am_mul Q e o i u t ∧ BYmError Q e o G i n t ∧
                ∀ x, BOTotal Q e o G n x → IntrinsicSum Q v t x""",
    "bym_pass": """theorem bym_pass (w : rw_marked Q e o f M D P)
            (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
            (fac : BBFactors Q e o G) : BOThin Q e o G ↔ BYmPass Q e o F G""",
    "bym_range": """theorem bym_range (w : rw_marked Q e o f M D P)
            (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
            ∃ b, rc_count Q e o b ∧ ∀ n r, rc_count Q e o n → Within Q e o b n →
              BYlCut Q e o n r →
              ∃ s l u d g, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
                Within Q e o r s ∧ Within Q e o s n ∧
                BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o s u ∧
                am_mul Q e o a u d ∧ Within Q e o d r ∧
                BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l ∧
                am_mul Q e o a l g ∧ Within Q e o g s""",
    "BYmRead": """def BYmRead (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n r v : X) : Prop :=
          BYmBase Q e o F (BFsKeep Q o
            (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) G) n r v""",
    "BYmResult": """def BYmResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
          BYlResult Q e o K L ∧ BYmCore Q e o ∧
          ∃ f M D P, rw_marked Q e o f M D P ∧
            (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
            (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
            ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
              ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BYmJoint Q e o f K L A B h i G""",
    "BYmFit": """def BYmFit (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (i j b : X) : Prop :=
          ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BOTotal Q e o G n x →
            ∃ v t, BYmError Q e o G i n t ∧ IntrinsicSum Q v t x ∧ BEBox Q e o j e n v""",
    "bym_start": """theorem bym_start (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
            (hi : rc_count Q e o i) (hm : rc_count Q e o m)
            (two : IntrinsicSum Q e e p) (pm : am_mul Q e o p m j)
            (hb : rc_count Q e o b) (late : BYmFit Q e o G i j b) :
            ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
              BOTotal Q e o G n x → BEBox Q e o m k n x""",
}


def check_order(name, statement):
    if name in EXPECTED:
        require(statement.split() == EXPECTED[name].split(), "Changed order or comparison in " + name)


def target_references(rows):
    """Pair every direct kernel reference in a type or definition with its source."""
    declarations = list(statements())
    for target in ("BUBSD", "BUClaim", "BUStep", "BUAdvance",
                   "BKQuestion", "BMoTest", "BRvTest", "BMvMeet", "BYlMarks", "BYlSmall",
                   "BYmMarks", "BYmPass", "BYmEvery", "BYmRead"):
        kernel = {name for name, row in rows.items()
                  if NS+target in row[3 if row[1] == "definition" else 4]}
        source = [(kind, name, location, " ".join(stmt.split()))
                  for kind, name, location, stmt in declarations
                  if name != target and re.search(r"\b"+target+r"\b", stmt)]
        require(kernel == {NS+entry[1] for entry in source} and len(source) == len(kernel),
                "Unmatched kernel references to " + target)
        yield target, source


def joint_clauses(rows, groups):
    """Keep surrounding binders and implications for each candidate found by name."""
    focus = set().union(*groups.values())
    focus.update(("BMagResult", "BCvResult", "byl_marks", "byl_limit", "byl_joint", "BYmPass", "BYmMarks", "BYmJoint",
                  "bym_limit", "bym_joint", "BYmGain"))
    for kind, name, location, source in statements():
        if name not in focus:
            continue
        row = rows[NS+name]
        deps = row[3 if kind == "def" else 4]
        for target in ("BOFades", "BUIndependent", "BUAdvance", "BOThin", "BCrSmall", "BUBSD"):
            if re.search(r"\b"+target+r"\b", source):
                require(NS+target in deps, "Missing direct reference in " + name)
        yield name, location, source


def inspect():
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
    # A proof may project just one clause of a larger result. Track the
    # expanded statement separately to avoid attributing every premise to it.
    focus = set(("BOThin BOFades BUFree BUIndependent BUChain BUAdvance BUBSD "
                 "BUClaim BUStep BVPick BVFresh BYjObserved BYjWeight BYjSmall BYjInside "
                 "BYjMark BYjCell BCrSmall BYlMarks BYlGrid BYlSmall BYlAt BYlValue BYlCut BYlTail BYlJoint BOAgree "
                 "BYmBase BYmRead BYmMarks BYmFit BYmGain BYmEvery BYmPass BYmError BYmJoint BUCoeff").split())
    print("Expanded statements only, restricted to the named tests")
    for name in ("bu_step", "byg_fixed", "bsm_advance", "bmv_meet", "bym_direct", "bym_range", "bym_gain", "bym_control", "bym_start", "bym_limit",
                 "bym_base", "bym_restore", "bym_every", "bym_pass", "bym_marks", "bym_joint", "bym_return"):
        print("statement", name, *sorted(focus & scopes[name]))
    # Separate a use of a conclusion in the *proof* from a statement
    # that actually supplies a particular relationship on the same row.
    checks = (
        ("bu_reading", {"BUCoeff", "BORepeat", "BOTotal"}, {"BUFree", "BOThin"}),
        ("bsm_advance", {"BUAdvance", "BORepeat", "BUCoeff"}, {"BOFades", "BOThin"}),
        ("bmv_meet", {"BUIndependent", "BOFades", "BUCoeff"}, {"BUClaim"}),
        ("bym_direct", {"BYmGain", "BYmFit", "BOThin", "BYmRead"}, {"BOFades", "BUIndependent", "BUCoeff"}),
        ("bym_limit", {"BYmFit", "BYmError", "BOTotal"}, {"BUFree", "BOThin", "BOFades"}),
        ("bym_pass", {"BYmPass", "BYmRead", "BORepeat", "BOThin"}, {"BUIndependent", "BOFades"}),
        ("bym_marks", {"BUIndependent", "BYmMarks", "BORepeat"}, {"BOFades", "BOThin", "BLWeight"}),
        ("BYmMarks", {"BUCoeff", "BUFree", "BGdPath", "BVLeft"}, {"BLWeight", "BORepeat", "BUIndependent"}),
        ("BYmRead", {"BYmBase", "BFsKeep", "BKAt"}, {"BORepeat", "BLWeight", "BOThin", "BVLeft"}),
        ("bym_joint", {"BUIndependent", "BYmEvery", "BYmPass", "BYmMarks", "BUCoeff", "BOFades"}, {"BUClaim"}),
    )
    for name, needed, excluded in checks:
        require(needed <= scopes[name] and not excluded & scopes[name], "Changed scope of " + name)
    for target, matches in target_references(rows):
        print(target, "direct references in statements and definitions", len(matches))
        for kind, name, location, statement in matches:
            if target == "BUAdvance" and kind == "theorem":
                print("Expanded", name, *sorted(focus & scopes[name]))
            # Print the actual surrounding clause, including the negative
            # occurrence in BDsLayer and the restriction in bxz_restrict.
            offset = statement.index(target + " Q e o")
            print(location, kind, name, statement[max(0, offset-64):offset+100])
    for left in ("BYmRead", "BYmPass", "BYmMarks", "BYmError", "BCrSmall", "BUFree", "BUIndependent"):
        for right in ("BOTotal", "BVPick", "BOThin", "BOFades", "BUIndependent"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
    for name in ("bym_direct", "bym_range", "bym_gain", "bym_control", "bym_start", "bym_limit",
                 "bym_base", "bym_restore", "bym_every", "bym_pass", "bym_marks", "bym_joint", "bym_return"):
        for target in ("BUIndependent", "BUFree", "BUChain", "BUAdvance", "BUCoeff",
                       "BVLeft", "BVPick", "BOThin", "BOFades", "BYjWeight", "BYjObserved",
                       "bym_range", "bym_pay", "bym_split", "bym_gain", "bym_control", "bym_limit",
                       "bym_pass", "bym_marks", "bym_restore", "bo_index", "bym_joint"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    for name, suppliers in sorted(DIRECT.items()):
        for helper in suppliers:
            require(qualified(helper) in rows[NS+name][3], "Missing proof dependency " + helper)
            print(name, "uses", helper)
    print("\nFull candidate statements, including outer restrictions and repeated binders")
    for name, location, source in joint_clauses(rows, groups):
        print(location, name)
        print(source)
    print("\nEvery clause mentioning the three further depth-zero tests and the moving-prime witness")
    for target, matches in target_references(rows):
        if target in {"BKQuestion", "BMoTest", "BRvTest", "BMvMeet"}:
            for kind, name, location, source in matches:
                print(target, location, kind, name)
                print(source)
    print("\nEarlier readings on the same row")
    focus = {"BUClaim", "BUBSD", "BUStep", "BUFree", "BUIndependent", "BOThin", "BOFades",
             "BUReading", "BMvMeet", "bmv_meet", "bsm_advance", "bu_step", "bu_reading",
             "bcn_marks", "bcn_sample", "bop_slice", "bsp_span", "BCnMark", "BCnSample",
             "BOpSlice", "BSlActive", "BSpMarked", "BSpSame", "BSpRed", "BCrSmall", "bcv_gaps", "bcr_start", "bo_index"}
    for kind, name, file, source in statements():
        if name in focus:
            print(file, kind, name)
            print(source)
    print("\nNew statements and definitions")
    for kind, name, file, source in statements():
        if not file.startswith("bsd-common-primes/"):
            continue
        check_order(name, source)
        print(file, kind, name)
        print(source)
    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
