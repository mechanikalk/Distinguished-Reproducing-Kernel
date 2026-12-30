"""Review one fixed cutoff, the same signed row and the same complementary sum.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_prime_tail import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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
    "BYlCut": """def BYlCut (Q : X → X → Prop) (e o n r : X) : Prop :=
          ∃ q u l p a b, BWnRoot Q e o n q ∧ IntrinsicSum Q q e u ∧
            BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l ∧
            rc_count Q e o l ∧ IntrinsicSum Q e e p ∧ am_mul Q e o p p a ∧
            am_mul Q e o a l b ∧ IntrinsicSum Q u b r""",
    "BYlPart": """def BYlPart (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n r u : X) : Prop :=
          BOScan Q e o (BLAt Q e o G
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n u""",
    "BYlValue": """def BYlValue (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n r v : X) : Prop :=
          ∀ u x, BYlPart Q e o G n r u → BOTotal Q e o G n x → IntrinsicSum Q v u x""",
    "BYlAt": """def BYlAt (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (m n : X) : Prop :=
          ∃ r v, BYlCut Q e o n r ∧ BYlValue Q e o G n r v ∧ BEBox Q e o m e n v""",
    "byl_step": """theorem byl_step (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
            (hm : rc_count Q e o m) (hc : rc_count Q e o c)
            (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ki : IntrinsicSum Q k e i)
            (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p a)
            (am : am_mul Q e o a m j) (ac : am_mul Q e o a c b)
            (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
            (save : ∀ l t, BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l →
              am_mul Q e o b l t → Within Q e o t n)
            (test : ∀ d v, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d n →
              BOTotal Q e o G d v →
                BEBox Q e o m i d v ∨ ∀ y, am_mul Q e o m v y → Box Q e o y c)
            (small : BYlAt Q e o G j n) (read : BOTotal Q e o G n x) :
            BEBox Q e o m k n x""",
    "byl_lower": """theorem byl_lower (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
            (hm : rc_count Q e o m) (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p a)
            (am : am_mul Q e o a m j) (hb : rc_count Q e o b)
            (late : ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G j n)
            (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ki : IntrinsicSum Q k e i)
            (old : BEAfter Q e o G m i) : BEAfter Q e o G m k""",
    "byl_limit": """theorem byl_limit (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
            (hm : rc_count Q e o m) (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p a)
            (am : am_mul Q e o a m j) (hb : rc_count Q e o b)
            (late : ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G j n) :
            BEAfter Q e o G m e""",
    "BYlCore": """def BYlCore (Q : X → X → Prop) (e o : X) : Prop :=
          (∀ n, rc_count Q e o n → ∃ r, BYlCut Q e o n r ∧ ∀ t, BYlCut Q e o n t → SameRow Q r t) ∧
          (∀ k, rc_count Q e o k →
            ∃ b, rc_count Q e o b ∧ ∀ n r x, rc_count Q e o n → Within Q e o b n →
              BYlCut Q e o n r → am_mul Q e o k r x → Within Q e o k r ∧ Within Q e o x n) ∧
          ∀ G, BOData Q e o G →
            (BOThin Q e o G ↔ BYlTail Q e o G) ∧
            (∀ n r, rc_count Q e o n → BYlCut Q e o n r →
              ∃ v, BYlValue Q e o G n r v ∧ ∀ y, BYlValue Q e o G n r y → SameRow Q v y) ∧
            (∀ n r v, rc_count Q e o n → BYlCut Q e o n r →
              (BYlValue Q e o (BODiv Q e o G) n r v ↔
                BOScan Q e o (BFsKeep Q o
                  (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)
                  (BKAt Q e o G n)) o n v)) ∧
            ∀ m p a j b, rc_count Q e o m → IntrinsicSum Q e e p → am_mul Q e o p p a →
              am_mul Q e o a m j → rc_count Q e o b →
              (∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G j n) →
              BEAfter Q e o G m e""",
    "byl_collect": """theorem byl_collect (w : rw_marked Q e o f M D P)
            (marks : BYlMarks Q e o f K L A B h G) :
            ∃ C H b, rc_count Q e o b ∧
              ∀ n r v c, rc_count Q e o n → Within Q e o b n → BYlCut Q e o n r →
                BYlGrid Q e o G n r v c →
                BOScan Q e o (BLAt Q e o G
                  (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r)
                    (fun p a => ¬ CountDvd Q e o p h ∧
                      ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                        CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n c""",
    "BYlSmall": """def BYlSmall (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
          ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
            ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
              ∃ r v c, BYlCut Q e o n r ∧ BYlGrid Q e o G n r v c ∧ BEBox Q e o m e n v""",
    "BYlJoint": """def BYlJoint (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
            (A B h i : X) (G : X → X → Prop) : Prop :=
          (BUIndependent Q e o A B i ↔ BYlMarks Q e o f K L A B h G) ∧
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYlSmall Q e o G) ∧
          (∀ n r v, rc_count Q e o n → BYlCut Q e o n r →
            (BYlValue Q e o G n r v ↔ ∃ c, BYlGrid Q e o G n r v c)) ∧
          (BUIndependent Q e o A B i →
            ∃ C H b, rc_count Q e o b ∧
              ∀ n r v c, rc_count Q e o n → Within Q e o b n → BYlCut Q e o n r →
                BYlGrid Q e o G n r v c →
                BOScan Q e o (BLAt Q e o G
                  (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r)
                    (fun p a => ¬ CountDvd Q e o p h ∧
                      ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                        CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n c)""",
    "BYlGrid": """def BYlGrid (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n r v c : X) : Prop :=
          ∃ s k u t z,
            BOTotal Q e o (BFsKeep Q o
              (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) G) n s ∧
            BOScan Q e o (BLAt Q e o G (BFsKeep Q o
              (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLIndex Q)) n) o n k ∧
            BYlPart Q e o G n r u ∧
            BOScan Q e o (BLAt Q e o G (BFsKeep Q o
              (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n c ∧
            IntrinsicSum Q v u t ∧ IntrinsicSum Q t c z ∧ IntrinsicSum Q s k z""",
    "byl_grid": """theorem byl_grid (w : rw_marked Q e o f M D P)
            (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
            (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
            BYlValue Q e o G n r v ↔ ∃ c, BYlGrid Q e o G n r v c""",
    "BYlTail": """def BYlTail (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
          ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
            ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G m n""",
    "BYlResult": """def BYlResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
          BYkResult Q e o K L ∧ BYlCore Q e o ∧
          ∃ f M D P, rw_marked Q e o f M D P ∧
            (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
            (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
            ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
              ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BYlJoint Q e o f K L A B h i G""",
    "byl_bound": """theorem byl_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
            (hm : rc_count Q e o m) (hc : rc_count Q e o c) (hk : rc_count Q e o k)
            (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
            (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
              BOTotal Q e o F i u → BEBox Q e o m k i u ∨ ∀ y, am_mul Q e o m u y → Box Q e o y c)
            (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
            (tally : BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l)
            (hf : rc_count Q e o a)
            (fl : am_mul Q e o a l d) (dr : Within Q e o d r)
            (fc : am_mul Q e o a c i) (il : am_mul Q e o i l t) (tn : Within Q e o t n)
            (fm : am_mul Q e o a m j) (ks : IntrinsicSum Q k e b)
            (abs : BOScan Q e o (BSmSize Q e o (BLAt Q e o F
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v) :
            BEBox Q e o j b n v""",
    "byl_inside": """theorem byl_inside (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
            (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
            BYlValue Q e o (BODiv Q e o G) n r v ↔
              BOScan Q e o (BFsKeep Q o
                (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)
                (BKAt Q e o G n)) o n v""",
    "BYlMarks": """def BYlMarks (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
            (A B h : X) (G : X → X → Prop) : Prop :=
          ∃ C H b, rc_count Q e o b ∧
            ∀ n r, rc_count Q e o n → Within Q e o b n → BYlCut Q e o n r →
              ∀ p x, CountPrime Q e o p → ¬ Within Q e o p r → Within Q e o p n →
                BLWeight Q e o G p x →
                ¬ CountDvd Q e o p h ∧
                ∃ m a s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                  CountRead Q e o (BVLeft Q e o A B p H) m a s ∧ SameRow Q a x""",
    "byl_range": """theorem byl_range (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
            ∃ b, rc_count Q e o b ∧ ∀ n r x, rc_count Q e o n → Within Q e o b n →
              BYlCut Q e o n r → am_mul Q e o k r x → Within Q e o k r ∧ Within Q e o x n""",
}


def check_order(name, statement):
    if name in EXPECTED:
        require(statement.split() == EXPECTED[name].split(), "Changed order or comparison in " + name)


def target_references(rows):
    """Pair every direct kernel reference in a type or definition with its source."""
    declarations = list(statements())
    for target in ("BUBSD", "BUClaim", "BUStep", "BUAdvance",
                   "BKQuestion", "BMoTest", "BRvTest", "BMvMeet", "BYlMarks", "BYlSmall"):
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
    focus.update(("BMagResult", "BCvResult", "byl_marks", "byl_limit", "byl_joint"))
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
                 "BYjMark BYjCell BCrSmall BYlMarks BYlGrid BYlSmall BYlAt BYlValue BYlCut BYlTail BYlJoint BOAgree").split())
    print("Expanded statements only, restricted to the named tests")
    for name in ("bu_step", "byg_fixed", "bsm_advance", "bmv_meet", "byl_direct", "byl_price", "byl_bound", "byl_step", "byl_limit", "byl_inside",
                 "byl_tail", "byl_grid", "byl_marks", "byl_collect", "byl_joint", "byl_return"):
        print("statement", name, *sorted(focus & scopes[name]))
    # Separate a use of a conclusion in the *proof* from a statement
    # that actually supplies a particular relationship on the same row.
    checks = (
        ("bu_reading", {"BUCoeff", "BORepeat", "BOTotal"}, {"BUFree", "BOThin"}),
        ("bsm_advance", {"BUAdvance", "BORepeat", "BUCoeff"}, {"BOFades", "BOThin"}),
        ("bmv_meet", {"BUIndependent", "BOFades", "BUCoeff"}, {"BUClaim"}),
        ("byl_direct", {"BYlAt", "BYlCut", "BOThin", "BKAt"}, {"BOFades", "BUIndependent", "BUCoeff"}),
        ("byl_limit", {"BYlAt", "BEAfter", "BOTotal"}, {"BUFree", "BOThin", "BOFades"}),
        ("byl_marks", {"BUIndependent", "BYlMarks", "BORepeat"}, {"BOFades", "BOThin"}),
        ("byl_grid", {"BYlGrid", "BYlValue", "BLWeight"}, {"BUIndependent", "BOThin"}),
        ("byl_collect", {"BYlMarks", "BYlGrid", "BVLeft"}, {"BUIndependent", "BOFades"}),
        ("byl_joint", {"BUIndependent", "BYlSmall", "BYlMarks", "BUCoeff", "BOFades"}, {"BUClaim"}),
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
    for left in ("BYlGrid", "BYlSmall", "BYlMarks", "BCrSmall", "BUFree", "BUIndependent"):
        for right in ("BOTotal", "BVPick", "BOThin", "BOFades", "BUIndependent"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
    for name in ("byl_direct", "byl_price", "byl_bound", "byl_step", "byl_limit", "byl_inside",
                 "byl_tail", "byl_grid", "byl_marks", "byl_collect", "byl_joint", "byl_return"):
        for target in ("BUIndependent", "BUFree", "BUChain", "BUAdvance", "BUCoeff",
                       "BVLeft", "BVPick", "BOThin", "BOFades", "BYjWeight", "BYjObserved",
                       "byl_range", "byl_lower", "byl_step", "byl_limit", "byl_grid",
                       "byl_collect", "byl_marks", "byl_inside", "byl_joint"):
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
        if not file.startswith("bsd-prime-tail/"):
            continue
        check_order(name, source)
        print(file, kind, name)
        print(source)
    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
