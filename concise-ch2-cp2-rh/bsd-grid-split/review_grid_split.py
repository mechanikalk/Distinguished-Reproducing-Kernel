"""Review the constraints on one prefix, one coefficient and one common prime support.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_grid_split import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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



# Pin binder order and the identities of the rows and the two marks.
EXPECTED = {
    "BYjWeight": """def BYjWeight (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
          ∀ p t, rc_count Q e o p → ¬ SameRow Q p o → F p t → rc_count Q e o t ∧
            ((CountPrime Q e o p ∧ ∃ l, am_mul Q e o p p l ∧ Within Q e o t l) ∨ SameRow Q t o)""",
    "BYjMark": """def BYjMark (Q : X → X → Prop) (e o h x y : X) : X → X → Prop :=
          BFsKeep Q o (BPgPrime Q e o h) (fun p t => BVCell Q e o p x y t)""",
    "BYjCell": """def BYjCell (Q : X → X → Prop) (e o A B p : X) (F G : X → X → Prop) (x y m z : X) : Prop :=
          ∃ a s b u t v j d r l, CountRead Q e o (BVLeft Q e o A B p F) m a s ∧
            CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x y)) m b u ∧
            BVCell Q e o p x y t ∧ IntrinsicSum Q b e a ∧ IntrinsicSum Q u t s ∧
            BGdJump Q e o (BOTotal Q e o G) p v ∧
            BGdJump Q e o (BOTotal Q e o (BODiv Q e o G)) p j ∧
            IntrinsicSum Q a v p ∧ IntrinsicSum Q b j p ∧ IntrinsicSum Q v e j ∧
            BOTotal Q e o (BFsKeep Q o (BVLeft Q e o A B p F) (BAOnes Q e)) m r ∧
            BOTotal Q e o (BFsKeep Q o (BVLeft Q e o A B p (BVInsert Q F x y)) (BAOnes Q e)) m l ∧
            IntrinsicSum Q l d r ∧ IntrinsicSum Q t d z ∧
            rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t m ∧
            rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d m""",
    "BYjRange": """def BYjRange (Q : X → X → Prop) (e o k : X) (G : X → X → Prop) : Prop :=
          ∀ m, rc_count Q e o m →
            (∀ l, rc_count Q e o l → ¬ SameRow Q l o →
              ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → Within Q e o b n →
                ∃ r u, BYjCut Q e o k m n r ∧ Within Q e o l r ∧ am_mul Q e o l r u ∧ Within Q e o u n) ∧
            ∀ n r v x s, rc_count Q e o n → BYjCut Q e o k m n r →
              BOScan Q e o (BSmSize Q e o (BLAt Q e o G
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v →
              am_mul Q e o m v x → am_mul Q e o n n s → Box Q e o x s""",
    "BYjCut": """def BYjCut (Q : X → X → Prop) (e o k m n r : X) : Prop :=
          rc_count Q e o r ∧ ¬ SameRow Q r o ∧
          ∃ z j a d g, am_mul Q e o r r z ∧ Within Q e o n z ∧ am_mul Q e o m k j ∧
            BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n a ∧
            am_mul Q e o j a d ∧ am_mul Q e o n d g ∧ Within Q e o g z""",
    "BYjTogether": """def BYjTogether (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
          ∀ m j, rc_count Q e o m → IntrinsicSum Q m m j → ∃ b, rc_count Q e o b ∧
            ∀ n s F x v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
            am_mul Q e o n n s → BOData Q e o F → BYjWeight Q e o F →
            BOTotal Q e o (BODiv Q e o G) n x →
            BOScan Q e o (BLAt Q e o G (BYjRest Q e o s F) n) o n v →
            ∃ u a y,
              BOScan Q e o (BLAt Q e o (BODiv Q e o G) F n) o n u ∧
              BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G) F n)) o n a ∧
              Box Q e o u a ∧ BEBox Q e o j s n a ∧
              am_mul Q e o s x y ∧ IntrinsicSum Q u v y ∧
              (BEBox Q e o j e n x → BEBox Q e o m s n v) ∧
              (BEBox Q e o j s n v → BEBox Q e o m e n x)""",
    "BYjInside": """def BYjInside (Q : X → X → Prop) (e o k : X) (G : X → X → Prop) : Prop :=
          ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
            ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
              ∃ r a, BYjCut Q e o k m n r ∧
                BOScan Q e o (BFsKeep Q o
                  (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)
                  (BKAt Q e o G n)) o n a ∧ BEBox Q e o m e n a""",
    "BYjRest": """def BYjRest (Q : X → X → Prop) (e o s : X) (F : X → X → Prop) (d x : X) : Prop :=
          ∃ u, BODiv Q e o F d u ∧ IntrinsicSum Q u x s""",
    "BYjLayer": """def BYjLayer (Q : X → X → Prop) (e o A B h j : X) (G : X → X → Prop) : Prop :=
          ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k (BODiv Q e o G) ∧
            BYjRange Q e o k (BODiv Q e o G) ∧
            (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o (BODiv Q e o G)) ∧
            (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYjInside Q e o k G) ∧
            ∀ F, BOData Q e o F → BYjWeight Q e o F →
              (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYjSmall Q e o G F)""",
    "byj_layer": """theorem byj_layer (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j) :
            BYjLayer Q e o A B h j G""",
    "BYjSmall": """def BYjSmall (Q : X → X → Prop) (e o : X) (G F : X → X → Prop) : Prop :=
          ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
            ∀ n s v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
              am_mul Q e o n n s →
              BOScan Q e o (BLAt Q e o G (BYjRest Q e o s F) n) o n v → BEBox Q e o m s n v""",
    "BYjTwo": """def BYjTwo (Q : X → X → Prop) (e o A B h : X) (C : X → Prop)
            (F G : X → X → Prop) (x y z v : X) : Prop :=
          ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
            BYjObserved Q e o A B h t F G x y ∧ BYjObserved Q e o A B h t F G z v ∧
            (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
              ∃ a b u r, BARead Q e o A B p (BVInsert Q F x y) a u ∧
                BARead Q e o A B p (BVInsert Q F z v) b r ∧ SameRow Q a b ∧ ¬ SameRow Q u r) ∧
            (BYjSmall Q e o G (BYjMark Q e o t x y) ↔ BYjSmall Q e o G (BYjMark Q e o t z v)) ∧
            ¬ ((BUFree Q e o A B C x ↔ BYjSmall Q e o G (BYjMark Q e o t x y)) ∧
               (BUFree Q e o A B C z ↔ BYjSmall Q e o G (BYjMark Q e o t z v)))""",
    "byj_two": """theorem byj_two (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (list : BVList Q e o A B i F)
            (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x) (free : BUFree Q e o A B C x)
            (hit : BUPoint Q e o A B z v) (new : BVFresh Q F z) (stop : ¬ BUFree Q e o A B C z)
            (apart : ¬ SameRow Q x z) : BYjTwo Q e o A B h C F G x y z v""",
    "BYjPair": """def BYjPair (Q : X → X → Prop) (e o A B h : X) (C : X → Prop)
            (F G : X → X → Prop) (x y : X) : Prop :=
          ∃ z v, BUPoint Q e o A B z v ∧ BVFresh Q F z ∧ C z ∧ ¬ BUFree Q e o A B C z ∧
            ¬ SameRow Q x z ∧ BYjTwo Q e o A B h C F G x y z v""",
    "byj_pair": """theorem byj_pair (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
            (pick : BVPick Q e o A B i C F) (ni : ¬ SameRow Q i o)
            (pt : BUPoint Q e o A B x y) (free : BUFree Q e o A B C x) :
            BYjPair Q e o A B h C F G x y""",
    "BYjObserved": """def BYjObserved (Q : X → X → Prop) (e o A B h t : X) (F G : X → X → Prop) (x y : X) : Prop :=
            (∀ p m z, CountPrime Q e o p → ¬ CountDvd Q e o p t → am_mul Q e o p p m →
              IntrinsicSum Q m e z → ¬ CountDvd Q e o p h ∧ BYjCell Q e o A B p F G x y m z) ∧
            BOData Q e o (BYjMark Q e o t x y) ∧ BYjWeight Q e o (BYjMark Q e o t x y) ∧
            (BOThin Q e o (BODiv Q e o G) ↔ BYjSmall Q e o G (BYjMark Q e o t x y))""",
    "byj_observed": """theorem byj_observed (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ht : rc_count Q e o t)
            (all : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
              ¬ CountDvd Q e o p h ∧ BPyStep Q e o A B p F G x y) :
            BYjObserved Q e o A B h t F G x y""",
    "byj_picked": """theorem byj_picked (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
            (pick : BVPick Q e o A B i C F) (pt : BUPoint Q e o A B x y) (free : BUFree Q e o A B C x) :
            BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
            ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BYjObserved Q e o A B h t F G x y""",
    "BYjStart": """def BYjStart (Q : X → X → Prop) (e o : X) : Prop :=
          ∃ n B h x y a d t, IntrinsicSum Q e e n ∧ hs_cube Q e o n B ∧ Whole Q e o B ∧
            BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧ am_mul Q e o n n d ∧ IntrinsicSum Q x n t ∧
            am_mul Q e o d t e ∧ IntrinsicSum Q n a o ∧
            BUPoint Q e o o B x y ∧ BUFree Q e o o B (fun _ => False) x ∧
            BUPoint Q e o o B a o ∧ ¬ BUFree Q e o o B (fun _ => False) a ∧
            BYjTwo Q e o o B h (fun _ => False) (fun _ _ => False) (BUCoeff Q e o o B h) x y a o""",
    "BYjCore": """def BYjCore (Q : X → X → Prop) (e o : X) : Prop :=
          (∀ T n c s b, CountRead Q e o T n c s → IntrinsicSum Q n e b →
            BOScan Q e o (BFsKeep Q o T (BAOnes Q e)) o n c ∧
            ∃ u z, BOTotal Q e o (BFsKeep Q o T (BAOnes Q e)) n u ∧ am_mul Q e o b c z ∧
              IntrinsicSum Q u s z) ∧
          ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
            ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
              (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G ∧ BYjRange Q e o k G) ∧
              BYjTogether Q e o G""",
    "BYjResult": """def BYjResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
          BYiResult Q e o K L ∧ BYjCore Q e o ∧ BYjStart Q e o ∧
          ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
            ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
              ∀ j, IntrinsicSum Q i e j → BYjLayer Q e o A B h j G ∧
                ∀ C F x y, BVPick Q e o A B i C F → BUPoint Q e o A B x y → BUFree Q e o A B C x →
                  (BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
                    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BYjObserved Q e o A B h t F G x y) ∧
                  (¬ SameRow Q i o → BYjPair Q e o A B h C F G x y)""",
}


def check_order(name, statement):
    if name in EXPECTED:
        require(statement.split() == EXPECTED[name].split(), "Changed order or comparison in " + name)


def target_references(rows):
    """Pair every direct kernel reference in a type or definition with its source."""
    declarations = list(statements())
    for target in ("BUBSD", "BUClaim", "BUStep", "BUAdvance"):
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
                 "BUClaim BUStep BVPick BVFresh BYjObserved BYjWeight BYjSmall BYjInside "
                 "BYjTwo BYjPair BYjMark BYjCell BYjLayer").split())
    print("Expanded statements only, restricted to the named tests")
    for name in ("bu_step", "byg_fixed", "bsm_advance", "bmv_meet", "byj_direct", "byj_inside",
                 "byj_layer", "byj_joint", "byj_picked", "byj_two", "byj_pair", "byj_start", "byj_return"):
        print("statement", name, *sorted(focus & scopes[name]))
    # Separate a use of a conclusion in the *proof* from a statement
    # that actually supplies a particular relationship on the same row.
    checks = (
        ("bu_reading", {"BUCoeff", "BORepeat", "BOTotal"}, {"BUFree", "BOThin"}),
        ("bsm_advance", {"BUAdvance", "BORepeat", "BUCoeff"}, {"BOFades", "BOThin"}),
        ("bmv_meet", {"BUIndependent", "BOFades", "BUCoeff"}, {"BUClaim"}),
        ("byj_direct", {"BYjTogether", "BUCoeff", "BORepeat"}, {"BOThin", "BUFree"}),
        ("byj_layer", {"BYjInside", "BOFades", "BUCoeff"}, {"BUFree", "BUIndependent"}),
        ("byj_joint", {"BYjObserved", "BVFresh", "BORepeat"}, {"BUFree", "BUIndependent"}),
        ("byj_pair", {"BVPick", "BYjTwo", "BUFree", "BYjSmall"}, {"BUIndependent", "BOFades"}),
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
    for left in ("BYjCell", "BYjMark", "BYjSmall", "BYjInside", "BUFree", "BUIndependent"):
        for right in ("BOTotal", "BYjTwo", "BOThin", "BOFades", "BUIndependent"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
    for name in ("byj_direct", "byj_layer", "byj_observed", "byj_joint", "byj_picked",
                 "byj_two", "byj_pair", "byj_start", "byj_return"):
        for target in ("BUIndependent", "BUFree", "BUChain", "BUAdvance", "BUCoeff",
                       "BVLeft", "BVPick", "BOThin", "BOFades", "BYjWeight", "BYjObserved",
                       "BYjInside", "byj_mark", "byj_small", "byj_cell", "byj_transfer",
                       "byj_bound", "byj_choose", "byj_sparse", "ba_alternative", "byj_pair", "byj_two"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    for name, suppliers in sorted(DIRECT.items()):
        for helper in suppliers:
            require(qualified(helper) in rows[NS+name][3], "Missing proof dependency " + helper)
            print(name, "uses", helper)
    print("\nEarlier readings on the same row")
    focus = {"BUClaim", "BUBSD", "BUStep", "BUFree", "BUIndependent", "BOThin", "BOFades",
             "BUReading", "BMvMeet", "bmv_meet", "bsm_advance", "bu_step", "bu_reading",
             "bcn_marks", "bcn_sample", "bop_slice", "bsp_span", "BCnMark", "BCnSample",
             "BOpSlice", "BSlActive", "BSpMarked", "BSpSame", "BSpRed"}
    for kind, name, file, source in statements():
        if name in focus:
            print(file, kind, name)
            print(source)
    print("\nNew statements and definitions")
    for kind, name, file, source in statements():
        if not file.startswith("bsd-grid-split/"):
            continue
        check_order(name, source)
        print(file, kind, name)
        print(source)
    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
