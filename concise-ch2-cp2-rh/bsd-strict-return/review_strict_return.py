"""Review the constraints on one strict replacement, one quotient row and the two different sums.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_strict_return import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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
    "BYkSplit": """def BYkSplit (Q : X → X → Prop) (e o : X) (G F R W : X → X → Prop) : Prop :=
          BGeAdd Q e o (BDsPass Q e o G (BYjRest Q e o e F)) (BDsPass Q e o R F) W""",
    "BYkPrefix": """def BYkPrefix (Q : X → X → Prop) (e o l : X) (G : X → X → Prop) (x y : X) : Prop :=
          (∀ p t, CountPrime Q e o p → Within Q e o p l → ¬ BVCell Q e o p x y t) ∧
          ∀ h R W, rc_count Q e o h → ¬ SameRow Q h o → BOData Q e o (BYjMark Q e o h x y) →
            BOData Q e o R → BOData Q e o W → BYkSplit Q e o G (BYjMark Q e o h x y) R W →
            ∀ n a, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n l → BODiv Q e o G n a →
              (∀ b, W n b → SameRow Q a b) ∧ (BCrSmall Q e o W → ∀ b, R n b → SameRow Q a b)""",
    "byk_prefix": """theorem byk_prefix (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
            (old : BUClosed Q e o A B C) (live : BULive Q e o A B x) (free : BUFree Q e o A B C x)
            (hl : rc_count Q e o l) :
            ∃ z v, BUPoint Q e o A B z v ∧ ¬ Whole Q e o v ∧ BUSpan Q e o A B C x z ∧
              BUFree Q e o A B C z ∧ ¬ BUSpan Q e o A B C z x ∧ BYkPrefix Q e o l G z v""",
    "BYkDepth": """def BYkDepth (Q : X → X → Prop) (e o A B h j : X) (G F : X → X → Prop) : Prop :=
          ∀ l R, BORepeat Q e o (BUCoeff Q e o A B h) l R →
            ((∃ W, BOData Q e o W ∧ BYkSplit Q e o G F R W ∧ BCrSmall Q e o W) ↔ SameRow Q j l) ∧
            ((∃ W, BOData Q e o W ∧ BYkSplit Q e o G F R W ∧ BOThin Q e o W) ↔
              SameRow Q j l ∧ BOFades Q e o (BUCoeff Q e o A B h) j)""",
    "byk_depth": """theorem byk_depth (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
            (two : IntrinsicSum Q e e n) (pre : BYkPrefix Q e o n G x y)
            (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (coeff : BOData Q e o (BYjMark Q e o t x y)) :
            BYkDepth Q e o A B h j G (BYjMark Q e o t x y)""",
    "BYkTrial": """def BYkTrial (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (x : X)
            (G R : X → X → Prop) (test : (X → X → Prop) → Prop) : Prop :=
          ∀ z v, BUPoint Q e o A B z v → BUSpan Q e o A B C x z →
            ¬ C z → ¬ BUSpan Q e o A B C z x →
            ∃ t W, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BOData Q e o (BYjMark Q e o t z v) ∧
              BOData Q e o W ∧ BYkSplit Q e o G (BYjMark Q e o t z v) R W ∧ test W""",
    "byk_trial": """theorem byk_trial (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
            (pick : BVPick Q e o A B i C F) (live : BULive Q e o A B x) (free : BUFree Q e o A B C x)
            (alt : BOData Q e o R) :
            (BYkTrial Q e o A B C x G R (BCrSmall Q e o) ↔ BOAgree Q e o (BODiv Q e o G) R) ∧
            (BYkTrial Q e o A B C x G R (BOThin Q e o) ↔
              BOAgree Q e o (BODiv Q e o G) R ∧ BOFades Q e o (BUCoeff Q e o A B h) j)""",
    "BYkCore": """def BYkCore (Q : X → X → Prop) (e o : X) : Prop :=
          ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
            ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
              BCrSmall Q e o G ∧
              (∀ F, BOData Q e o F → BYkSplit Q e o G F (BODiv Q e o G) (BODiv Q e o G)) ∧
              ∀ C x, BUClosed Q e o A B C → BULive Q e o A B x → BUFree Q e o A B C x →
                ∀ l, rc_count Q e o l →
                  ∃ z v, BUPoint Q e o A B z v ∧ ¬ Whole Q e o v ∧ BUSpan Q e o A B C x z ∧
                    BUFree Q e o A B C z ∧ ¬ BUSpan Q e o A B C z x ∧ BYkPrefix Q e o l G z v""",
    "BYkJoint": """def BYkJoint (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop) (F G : X → X → Prop) (x : X) : Prop :=
          (∀ l, rc_count Q e o l → ∃ z v t, BUPoint Q e o A B z v ∧ ¬ Whole Q e o v ∧
            BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z ∧ ¬ BUSpan Q e o A B C z x ∧
            BVPick Q e o A B j (BUSpan Q e o A B C z) (BVInsert Q F z v) ∧
            rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BYjObserved Q e o A B h t F G z v ∧
            BYkPrefix Q e o l G z v ∧ BYkDepth Q e o A B h j G (BYjMark Q e o t z v)) ∧
          ∀ R, BOData Q e o R →
            (BYkTrial Q e o A B C x G R (BCrSmall Q e o) ↔ BOAgree Q e o (BODiv Q e o G) R) ∧
            (BYkTrial Q e o A B C x G R (BOThin Q e o) ↔
              BOAgree Q e o (BODiv Q e o G) R ∧ BOFades Q e o (BUCoeff Q e o A B h) j)""",
    "byk_joint": """theorem byk_joint (w : rw_marked Q e o f M D P)
            (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
            (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
            (pick : BVPick Q e o A B i C F) (live : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
            BYkJoint Q e o A B h j C F G x""",
    "BYkStart": """def BYkStart (Q : X → X → Prop) (e o : X) : Prop :=
          ∃ n B h x y, IntrinsicSum Q e e n ∧ hs_cube Q e o n B ∧ Whole Q e o B ∧
            BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧ BUPoint Q e o o B x y ∧
            BUFree Q e o o B (fun _ => False) x ∧
            BYkJoint Q e o o B h e (fun _ => False) (fun _ _ => False) (BUCoeff Q e o o B h) x""",
    "BYkResult": """def BYkResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
          BYjResult Q e o K L ∧ BYkCore Q e o ∧ BYkStart Q e o ∧
          ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
            ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
              ∀ j, IntrinsicSum Q i e j →
                ∀ C F x, BVPick Q e o A B i C F → BULive Q e o A B x → BUFree Q e o A B C x →
                  BYkJoint Q e o A B h j C F G x""",
    "byk_force": """theorem byk_force (w : rw_marked Q e o f M D P)
            (data : BOData Q e o H) (alt : BOData Q e o R)
            (coeff : BOData Q e o F) (weight : BYjWeight Q e o F)
            (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
            (blank : ∀ q t, CountPrime Q e o q → CountDvd Q e o q d → F q t → SameRow Q t o)
            (hk : rc_count Q e o k)
            (wide : BVOutside Q e o (fun p => ∃ t, F p t ∧
              ∀ q u, am_mul Q e o p p q → am_mul Q e o k t u → Within Q e o q u))
            (old : BCrSmall Q e o H)
            (base : BOData Q e o V) (out : BOData Q e o W)
            (left : BGeAdd Q e o V (BDsPass Q e o H F) H)
            (right : BGeAdd Q e o V (BDsPass Q e o R F) W)
            (small : BCrSmall Q e o W)
            (ha : H d a) (hb : R d b) : SameRow Q a b""",
    "byk_mark": """theorem byk_mark (w : rw_marked Q e o f M D P)
            (data : BOData Q e o G) (old : BCrSmall Q e o (BODiv Q e o G))
            (hy : ZRational Q e o y) (ny : ¬ Whole Q e o y)
            (ht : rc_count Q e o h) (nt : ¬ SameRow Q h o)
            (coeff : BOData Q e o (BYjMark Q e o h x y))
            (alt : BOData Q e o R) (out : BOData Q e o W)
            (split : BYkSplit Q e o G (BYjMark Q e o h x y) R W)
            (small : BCrSmall Q e o W)
            (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
            (miss : ∀ q t, CountPrime Q e o q → CountDvd Q e o q d → ¬ BVCell Q e o q x y t)
            (da : BODiv Q e o G d a) (db : R d b) : SameRow Q a b""",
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


def joint_clauses(rows, groups):
    """Keep surrounding binders and implications for each candidate found by name."""
    focus = set().union(*groups.values())
    focus.update(("BMagResult", "BCvResult", "byk_depth", "byk_trial", "byk_joint"))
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
                 "BYjMark BYjCell BCrSmall BYkPrefix BYkDepth BYkSplit BYkTrial BYkJoint BOAgree").split())
    print("Expanded statements only, restricted to the named tests")
    for name in ("bu_step", "byg_fixed", "bsm_advance", "bmv_meet", "byk_direct", "byk_first",
                 "byk_force", "byk_mark", "byk_prefix", "byk_trial", "byk_depth", "byk_joint", "byk_return"):
        print("statement", name, *sorted(focus & scopes[name]))
    # Separate a use of a conclusion in the *proof* from a statement
    # that actually supplies a particular relationship on the same row.
    checks = (
        ("bu_reading", {"BUCoeff", "BORepeat", "BOTotal"}, {"BUFree", "BOThin"}),
        ("bsm_advance", {"BUAdvance", "BORepeat", "BUCoeff"}, {"BOFades", "BOThin"}),
        ("bmv_meet", {"BUIndependent", "BOFades", "BUCoeff"}, {"BUClaim"}),
        ("byk_direct", {"BCrSmall", "BUFree", "BUCoeff", "BYkPrefix"}, {"BOThin", "BOFades", "BVPick"}),
        ("byk_first", {"BCrSmall", "BUCoeff", "BORepeat"}, {"BUFree", "BOThin", "BOFades"}),
        ("byk_force", {"BGeAdd", "BDsPass", "BCrSmall"}, {"BUCoeff", "BUFree", "BOThin"}),
        ("byk_depth", {"BYkPrefix", "BORepeat", "BUCoeff", "BOFades"}, {"BUFree", "BVPick"}),
        ("byk_trial", {"BYkTrial", "BOAgree", "BVPick", "BOFades"}, {"BUIndependent", "BUAdvance"}),
        ("byk_joint", {"BVPick", "BYjObserved", "BYkDepth", "BUFree", "BOFades"}, {"BUIndependent"}),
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
    for left in ("BYkPrefix", "BYkSplit", "BYkTrial", "BCrSmall", "BUFree", "BUIndependent"):
        for right in ("BOTotal", "BVPick", "BOThin", "BOFades", "BUIndependent"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
    for name in ("byk_direct", "byk_first", "byk_force", "byk_split", "byk_mark", "byk_prefix",
                 "byk_depth", "byk_trial", "byk_joint", "byk_start", "byk_return"):
        for target in ("BUIndependent", "BUFree", "BUChain", "BUAdvance", "BUCoeff",
                       "BVLeft", "BVPick", "BOThin", "BOFades", "BYjWeight", "BYjObserved",
                       "byk_pole", "byk_width", "byk_force", "byk_split", "bo_index", "bmag_small",
                       "byk_first", "bcr_start", "byk_prefix", "byk_depth", "byk_trial"):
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
        if not file.startswith("bsd-strict-return/"):
            continue
        check_order(name, source)
        print(file, kind, name)
        print(source)
    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
