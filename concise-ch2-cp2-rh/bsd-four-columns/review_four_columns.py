"""Review fourth moments, prime omissions and the joint rank tests.

Keep source clauses, expanded statements, elaborated inputs and proof
references separate. A search by literal row names can miss renamed
binders and does not decide what follows from the datum.
"""
import gzip
import json
import re

from check_four_columns import CORE_ENTRY, DIRECT, ENTRY, NS, SAVED, points, qualified, require
from review_column_pairs import (
    read_sources, COLUMN_RULES, column_inputs as prior_inputs,
    check_order as ordered_parts, generated_references, joint_conclusions as earlier_conclusions,
    joint_scope, reduction_context, restrictions as earlier_restrictions,
    joint_inputs, mass_scope, REDUCTIONS, check_alternative, check_prefix_rank,
    check_rank, dependency_path, frontier, index, measurements,
)


def statements():
    """Read definitions and signatures from the same ledger as the proof graph."""
    sources = json.loads((SAVED / "summary.json").read_text())["sources"]
    yield from read_sources(sources)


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
    require({"BZaJoint", "bza_meet", "bza_locked"} <= paired - equivalent and
            {"bza_pick", "bza_uniform"} <= square, "Check the shared depth and reading for all A, B")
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
               "BMvPair", "BYdFlat", "BYdRecover", *COLUMN_RULES, *FOUR_RULES]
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


# Check the argument order as well as the body. Even an extra premise between
# two unchanged universal clauses can narrow the class of primes or lists.
FOUR_RULES = {
    "BZaEval": (
        "def BZaEval (Q : X → X → Prop) (e o a b c d i v : X) : Prop :=",
        "∃ l m n r s, am_mul Q e o a i l ∧ IntrinsicSum Q l b m ∧ am_mul Q e o m i n ∧",
        "IntrinsicSum Q n c r ∧ am_mul Q e o r i s ∧ IntrinsicSum Q s d v",
    ),
    "BZaSign": (
        "def BZaSign (Q : X → X → Prop) (e o p t v : X) : Prop :=",
        "∃ r, BYzRoot Q e o p o t r ∧ IntrinsicSum Q r v e",
    ),
    "BZaCell": (
        "def BZaCell (Q : X → X → Prop) (e o p a b c d i v : X) : Prop :=",
        "∃ t, BZaEval Q e o a b c d i t ∧ BZaSign Q e o p t v",
    ),
    "BZaCol": (
        "def BZaCol (Q : X → X → Prop) (e o p i a b c d s : X) : Prop :=",
        "BZaCell Q e o p a b c d i s",
    ),
    "BZaTimes": (
        "def BZaTimes (Q : X → X → Prop) (e o : X) (F G : X → X → X → X → X → Prop)",
        "(a b c d s : X) : Prop :=",
        "∃ u v, F a b c d u ∧ G a b c d v ∧ am_mul Q e o u v s",
    ),
    "BZaFold": (
        "def BZaFold (Q : X → X → Prop) (e o p : X) (F : X → X → X → X → X → Prop)",
        "(_a b c d s : X) : Prop :=",
        "BYzSum Q e o p (F b c d) s",
    ),
    "BZaSum": (
        "def BZaSum (Q : X → X → Prop) (e o p : X) (F : X → X → X → X → X → Prop)",
        "(s : X) : Prop :=",
        "BZaFold Q e o p (BZaFold Q e o p (BZaFold Q e o p (BZaFold Q e o p F))) o o o o s",
    ),
    "BZaTrace": (
        "def BZaTrace (Q : X → X → Prop) (e o p a b c d s : X) : Prop :=",
        "BYzSum Q e o p (BZaCell Q e o p a b c d) s",
    ),
    "BZaFour": (
        "def BZaFour (Q : X → X → Prop) (e o p x y z i : X) : X → X → X → X → X → Prop :=",
        "BZaTimes Q e o (BZaTimes Q e o (BZaCol Q e o p x) (BZaCol Q e o p y))",
        "(BZaTimes Q e o (BZaCol Q e o p z) (BZaCol Q e o p i))",
    ),
    "BZaPower": (
        "def BZaPower (Q : X → X → Prop) (e o p : X) : X → X → X → X → X → Prop :=",
        "BZaTimes Q e o (BZaTimes Q e o (BZaTrace Q e o p) (BZaTrace Q e o p))",
        "(BZaTimes Q e o (BZaTrace Q e o p) (BZaTrace Q e o p))",
    ),
    "BZaPair": (
        "def BZaPair (Q : X → X → Prop) (x y z r : X) : Prop :=",
        "(SameRow Q x y ∧ SameRow Q z r) ∨ (SameRow Q x z ∧ SameRow Q y r) ∨",
        "(SameRow Q x r ∧ SameRow Q y z)",
    ),
    "BZaRise": (
        "def BZaRise (Q : X → X → Prop) (e o t a b c : X) : Prop :=",
        "∃ r, am_mul Q e o t b r ∧ IntrinsicSum Q a r c",
    ),
    "BZaVia": (
        "def BZaVia (Q : X → X → Prop) (e o A B C D : X) (F : X → X → X → X → X → Prop)",
        "(a b c d t s : X) : Prop :=",
        "∃ a₁ b₁ c₁ d₁, BZaRise Q e o t a A a₁ ∧ BZaRise Q e o t b B b₁ ∧",
        "BZaRise Q e o t c C c₁ ∧ BZaRise Q e o t d D d₁ ∧ F a₁ b₁ c₁ d₁ s",
    ),
    "BZaOrbit": (
        "def BZaOrbit (Q : X → X → Prop) (e o A B q h t C D E : X) : Prop :=",
        "∃ r z j l m n a b f g k α β γ i,",
        "am_mul Q e o q h r ∧ IntrinsicSum Q r r z ∧ IntrinsicSum Q z r C ∧ am_mul Q e o C h j ∧",
        "hs_cube Q e o q l ∧ am_mul Q e o q l m ∧ am_mul Q e o A l a ∧ am_mul Q e o B m b ∧",
        "am_mul Q e o t t n ∧ am_mul Q e o n n f ∧ am_mul Q e o n f g ∧ am_mul Q e o a f k ∧",
        "IntrinsicSum Q j k D ∧ am_mul Q e o b g i ∧ am_mul Q e o r h α ∧",
        "IntrinsicSum Q α k β ∧ am_mul Q e o β h γ ∧ IntrinsicSum Q γ i E",
    ),
    "BZaFourth": (
        "def BZaFourth (Q : X → X → Prop) (e o p d a t u : X) : Prop :=",
        "∃ s q r j, am_mul Q e o t t s ∧ am_mul Q e o s s q ∧ am_mul Q e o a q r ∧",
        "IntrinsicSum Q d r j ∧ BVAt Q e o p j u",
    ),
    "BZaLast": (
        "def BZaLast (Q : X → X → Prop) (e o n p : X) : Prop :=",
        "CountPrime Q e o p ∧ Within Q e o p n ∧",
        "∀ q, CountPrime Q e o q → Within Q e o q n → Within Q e o q p",
    ),
    "BZaOne": (
        "def BZaOne (Q : X → X → Prop) (e o A B h i : X) : Prop :=",
        "∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →",
        "∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o N n →",
        "BMvPick Q e o A B h i t e k n",
    ),
    "BZaAll": (
        "def BZaAll (Q : X → X → Prop) (e o A B h i : X) : Prop :=",
        "∀ k, rc_count Q e o k → ¬ SameRow Q k o →",
        "∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o N n →",
        "∀ p g H x, CountPrime Q e o p → ¬ CountDvd Q e o p h →",
        "am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o A B g) i H →",
        "BOTotal Q e o H n x → BEBox Q e o k e n x",
    ),
    "BZaMarks": (
        "def BZaMarks (Q : X → X → Prop) (e o A B h k : X) (G : X → X → Prop) : Prop :=",
        "∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧",
        "∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →",
        "∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →",
        "∀ F R, BCuList Q e o A B i F → BCuList Q e o A B j R →",
        "∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →",
        "BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G →",
        "∀ a y z, BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G n a →",
        "am_mul Q e o m a y → am_mul Q e o n n z → Box Q e o y z",
    ),
    "BZaEdge": (
        "def BZaEdge (Q : X → X → Prop) (e o A B h k : X) (F G : X → X → Prop) : Prop :=",
        "∀ m, rc_count Q e o m → ¬ SameRow Q m o →",
        "∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →",
        "(∃ p, BZaLast Q e o n p) ∧ ∀ p, BZaLast Q e o n p →",
        "¬ CountDvd Q e o p h ∧ BYyHit Q e o A B p k F G ∧",
        "∃ u, BMvRead Q e o A B p k F G n u ∧ BEBox Q e o m e n u",
    ),
    "BZaCore": (
        "def BZaCore (Q : X → X → Prop) (e o : X) : Prop :=",
        "(∀ p x y z i, CountPrime Q e o p →",
        "rc_count Q e o x → Smaller Q e o x p → rc_count Q e o y → Smaller Q e o y p →",
        "rc_count Q e o z → Smaller Q e o z p → rc_count Q e o i → Smaller Q e o i p →",
        "¬ BZaPair Q x y z i → ∃ s, BZaSum Q e o p (BZaFour Q e o p x y z i) s ∧ SameRow Q s o) ∧",
        "(∀ p u g i c r x y n, CountPrime Q e o p → IntrinsicSum Q e e u → IntrinsicSum Q u e g →",
        "am_mul Q e o p p i → am_mul Q e o p i c → am_mul Q e o p c r →",
        "am_mul Q e o p r x → am_mul Q e o p x y → am_mul Q e o g y n →",
        "∃ s, BZaSum Q e o p (BZaPower Q e o p) s ∧ Within Q e o s n) ∧",
        "(∀ A B h p a b v u g k q z i c m, CountPrime Q e o p →",
        "Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ CountDvd Q e o p h →",
        "BUCoeff Q e o A B h p a → am_mul Q e o a a b → am_mul Q e o b b v →",
        "IntrinsicSum Q e e u → IntrinsicSum Q u e g → IntrinsicSum Q u u k →",
        "am_mul Q e o k g q → am_mul Q e o k q z → am_mul Q e o p p i →",
        "am_mul Q e o p i c → am_mul Q e o z c m → Within Q e o v m) ∧",
        "(∀ A B h r, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → rc_count Q e o r →",
        "∃ T, rc_count Q e o T ∧ ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p h →",
        "Within Q e o T p → BUCoeff Q e o A B h p a →",
        "∃ c d j, rc_count Q e o c ∧ Box Q e o a c ∧ IntrinsicSum Q c e d ∧",
        "am_mul Q e o r d j ∧ Within Q e o j p)",
    ),
    "BZaJoint": (
        "def BZaJoint (Q : X → X → Prop) (e o : X) : Prop :=",
        "(∀ n p q, BZaLast Q e o n p → BZaLast Q e o n q → SameRow Q p q) ∧",
        "(∀ t, rc_count Q e o t → ¬ SameRow Q t o →",
        "∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → Within Q e o b n →",
        "(∃ p, BZaLast Q e o n p) ∧ ∀ p, BZaLast Q e o n p → ¬ CountDvd Q e o p t) ∧",
        "∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →",
        "∀ k G, BORepeat Q e o (BUCoeff Q e o A B h) k G →",
        "(BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZaOne Q e o A B h k) ∧",
        "(BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZaAll Q e o A B h k) ∧",
        "∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →",
        "((BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔",
        "(∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧",
        "BYyChecks Q e o A B h i j k G C D F R) ∧ BZaMarks Q e o A B h k G) ∧",
        "((BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔",
        "∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧",
        "∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →",
        "BZaEdge Q e o A B h k (fun x y => I x y ∨ J x y) G)",
    ),
    "BZaResult": (
        "def BZaResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=",
        "BYzResult Q e o K L ∧ BZaCore Q e o ∧ BZaJoint Q e o",
    ),
}


def restrictions():
    return {**earlier_restrictions(), **FOUR_RULES}


def check_order(name, definition, ordered):
    ordered_parts(name, definition, ordered)
    if name in FOUR_RULES:
        line = " ".join(definition.split())
        require(line[line.index("def "):] == " ".join(ordered),
                "Recheck binding in " + name + " including intervening clauses")


# These are complete theorem signatures. In particular, the two directions
# of the prime test have distinct hypotheses, both visible here.
FOUR_STATEMENTS = {
    "bza_trace": (
        "theorem bza_trace (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(trace : BYzTrace Q e o A p B a) (read : BYzSum Q e o p (BZaCell Q e o p e o A B) v) : "
        "SameRow Q a v"),
    "bza_spread": (
        "theorem bza_spread (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(read : BZaSum Q e o p (BZaPower Q e o p) s) : "
        "BZaSum Q e o p (fun x y z i => BZaSum Q e o p (BZaFour Q e o p x y z i)) s"),
    "bza_unpaired": (
        "theorem bza_unpaired (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(hx : rc_count Q e o x) (xp : Smaller Q e o x p) "
        "(hy : rc_count Q e o y) (yp : Smaller Q e o y p) "
        "(hz : rc_count Q e o z) (zp : Smaller Q e o z p) "
        "(hi : rc_count Q e o i) (ip : Smaller Q e o i p) "
        "(miss : ¬ BZaPair Q x y z i) "
        "(read : BZaSum Q e o p (BZaFour Q e o p x y z i) s) : SameRow Q s o"),
    "bza_upper": (
        "theorem bza_upper (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g) "
        "(pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c) (pc : am_mul Q e o p c r) "
        "(pr : am_mul Q e o p r x) (xy : am_mul Q e o p x y) (vs : am_mul Q e o g y n) "
        "(read : BZaSum Q e o p (BZaPower Q e o p) s) : Within Q e o s n"),
    "bza_four": (
        "theorem bza_four (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(_hd : Whole Q e o d) (ha : Whole Q e o a) (non : ¬ BVNull Q e o p a) "
        "(two : IntrinsicSum Q e e u) (four : IntrinsicSum Q u u v) "
        "(_hc : rc_count Q e o c) (_cp : Smaller Q e o c p) "
        "(col : BCvRow Q e o p C (fun t => BZaFourth Q e o p d a t c)) "
        "(read : CountRead Q e o C p x b) : Within Q e o x v"),
    "bza_orbit": (
        "theorem bza_orbit (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(hq : rc_count Q e o q) (qp : Smaller Q e o q p) (nq : ¬ SameRow Q q o) "
        "(hh : rc_count Q e o h) "
        "(ht : rc_count Q e o t) (tp : Smaller Q e o t p) (nt : ¬ SameRow Q t o) "
        "(orbit : BZaOrbit Q e o A B q h t C' D' E) "
        "(left : BZaTrace Q e o p e o A B s) (right : BZaTrace Q e o p q C' D' E u) : "
        "SameRow Q s u"),
    "bza_pay": (
        "theorem bza_pay (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (na : ¬ BVNull Q e o p A) "
        "(two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g) "
        "(four : IntrinsicSum Q u u k) (ng : ¬ CountDvd Q e o p g) "
        "(hq : rc_count Q e o q) (qp : Smaller Q e o q p) (nq : ¬ SameRow Q q o) "
        "(hc : rc_count Q e o c) "
        "(initial : BZaTrace Q e o p e o A B a) "
        "(aa : am_mul Q e o a a b) (bb : am_mul Q e o b b v) (hv : rc_count Q e o v) "
        "(hl : rc_count Q e o l) (le : IntrinsicSum Q l e p) "
        "(lv : am_mul Q e o l v m) "
        "(read : BYzSum Q e o p (fun d y => BYzSum Q e o p (BZaPower Q e o p q c d) y) s) "
        "(ks : am_mul Q e o k s y) : Within Q e o m y"),
    "bza_cost": (
        "theorem bza_cost (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (na : ¬ BVNull Q e o p A) "
        "(two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g) "
        "(four : IntrinsicSum Q u u k) (ng : ¬ CountDvd Q e o p g) "
        "(initial : BZaTrace Q e o p e o A B a) "
        "(aa : am_mul Q e o a a b) (bb : am_mul Q e o b b v) (hv : rc_count Q e o v) "
        "(ht : rc_count Q e o t) (te : IntrinsicSum Q t e p) "
        "(tv : am_mul Q e o t v l) (pl : am_mul Q e o p l j) (tj : am_mul Q e o t j x) "
        "(read : BZaSum Q e o p (BZaPower Q e o p) s) "
        "(ks : am_mul Q e o k s y) : rc_count Q e o s ∧ Within Q e o x y"),
    "bza_reduce": (
        "theorem bza_reduce (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(ht : rc_count Q e o t) (te : IntrinsicSum Q t e p) "
        "(two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g) (four : IntrinsicSum Q u u k) "
        "(twelve : am_mul Q e o k g q) (forty : am_mul Q e o k q z) "
        "(hv : rc_count Q e o v) (hl : rc_count Q e o l) (hs : rc_count Q e o s) "
        "(tv : am_mul Q e o t v l) (pl : am_mul Q e o p l j) (tj : am_mul Q e o t j b) "
        "(fs : am_mul Q e o k s a) (bound : Within Q e o b a) "
        "(pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c) "
        "(pc : am_mul Q e o p c r) (pr : am_mul Q e o p r x) (xy : am_mul Q e o p x y) "
        "(vs : am_mul Q e o g y n) (upper : Within Q e o s n) (mp : am_mul Q e o z c m) : "
        "Within Q e o v m"),
    "bza_axis": (
        "theorem bza_axis (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h) "
        "(null : BVNull Q e o p A) "
        "(ab : BUCoeff Q e o A B h p a) (aa : am_mul Q e o a a b) "
        "(two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v) "
        "(six : IntrinsicSum Q v v k) (ku : am_mul Q e o k u l) "
        "(lp : am_mul Q e o l p m) : Within Q e o b m"),
    "bza_axis_four": (
        "theorem bza_axis_four (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h) "
        "(null : BVNull Q e o p A) "
        "(ab : BUCoeff Q e o A B h p a) (aa : am_mul Q e o a a b) "
        "(bb : am_mul Q e o b b v) (two : IntrinsicSum Q e e u) "
        "(three : IntrinsicSum Q u e g) (four : IntrinsicSum Q u u k) "
        "(twelve : am_mul Q e o k g q) (forty : am_mul Q e o k q z) "
        "(pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c) "
        "(mp : am_mul Q e o z c m) : Within Q e o v m"),
    "bza_quartic": (
        "theorem bza_quartic (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h) "
        "(ab : BUCoeff Q e o A B h p a) (aa : am_mul Q e o a a b) (bb : am_mul Q e o b b v) "
        "(two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g) "
        "(four : IntrinsicSum Q u u k) "
        "(twelve : am_mul Q e o k g q) (forty : am_mul Q e o k q z) "
        "(pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c) (mp : am_mul Q e o z c m) : "
        "Within Q e o v m"),
    "bza_save": (
        "theorem bza_save (w : rw_marked Q e o f M D P) (hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(mask : BUMask Q e o A B h) (hr : rc_count Q e o r) : "
        "∃ T, rc_count Q e o T ∧ ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p h → "
        "Within Q e o T p → BUCoeff Q e o A B h p a → "
        "∃ c d j, rc_count Q e o c ∧ Box Q e o a c ∧ IntrinsicSum Q c e d ∧ "
        "am_mul Q e o r d j ∧ Within Q e o j p"),
    "bza_last_prime": (
        "theorem bza_last_prime (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) "
        "(hp : CountPrime Q e o p) (pn : Within Q e o p n) : "
        "∃ q, BZaLast Q e o n q"),
    "bza_last_unique": (
        "theorem bza_last_unique (w : rw_marked Q e o f M D P) "
        "(left : BZaLast Q e o n p) (right : BZaLast Q e o n q) : SameRow Q p q"),
    "bza_eventually": (
        "theorem bza_eventually (w : rw_marked Q e o f M D P) "
        "(ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) : "
        "∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → Within Q e o b n → "
        "(∃ p, BZaLast Q e o n p) ∧ ∀ p, BZaLast Q e o n p → ¬ CountDvd Q e o p t"),
    "bza_pick": (
        "theorem bza_pick (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) "
        "(pick : ∀ k, rc_count Q e o k → ¬ SameRow Q k o → "
        "∀ t, rc_count Q e o t → ¬ SameRow Q t o → "
        "∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → "
        "Within Q e o N n → BMvPick Q e o A B h i t e k n) : BOThin Q e o G"),
    "bza_uniform": (
        "theorem bza_uniform (w : rw_marked Q e o f M D P) (hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) "
        "(thin : BOThin Q e o G) : "
        "∀ k, rc_count Q e o k → ¬ SameRow Q k o → "
        "∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o N n → "
        "∀ p g H x, CountPrime Q e o p → ¬ CountDvd Q e o p h → "
        "am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o A B g) i H → "
        "BOTotal Q e o H n x → BEBox Q e o k e n x"),
    "bza_tests": (
        "theorem bza_tests (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) : "
        "(BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZaOne Q e o A B h i) ∧ "
        "(BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZaAll Q e o A B h i)"),
    "bza_marks": (
        "theorem bza_marks (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) k G) "
        "(all : BZaAll Q e o A B h k) : BZaMarks Q e o A B h k G"),
    "bza_meet": (
        "theorem bza_meet (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) k G) "
        "(hi : rc_count Q e o i) (hj : rc_count Q e o j) (sum : IntrinsicSum Q i j k) : "
        "(BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔ "
        "(∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧ "
        "BYyChecks Q e o A B h i j k G C D F R) ∧ BZaMarks Q e o A B h k G"),
    "bza_edge": (
        "theorem bza_edge (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) k G) "
        "(first : BCuList Q e o A B i F) (second : BCuList Q e o A B j R) "
        "(sum : IntrinsicSum Q i j k) : "
        "BZaEdge Q e o A B h k (fun x y => F x y ∨ R x y) G ↔ "
        "BYyFit Q e o A B h k (fun x y => F x y ∨ R x y) G ∧ "
        "BOFades Q e o (BUCoeff Q e o A B h) k"),
    "bza_locked": (
        "theorem bza_locked (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) k G) "
        "(hi : rc_count Q e o i) (hj : rc_count Q e o j) (sum : IntrinsicSum Q i j k) : "
        "(BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔ "
        "∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧ "
        "∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J → "
        "BZaEdge Q e o A B h k (fun x y => I x y ∨ J x y) G"),
    "bza_core": (
        "theorem bza_core (w : rw_marked Q e o f M D P) : BZaCore Q e o"),
    "bza_joint": (
        "theorem bza_joint (w : rw_marked Q e o f M D P) : BZaJoint Q e o"),
}


def joint_conclusions():
    return {**earlier_conclusions(), **FOUR_STATEMENTS}


def column_inputs(records, scopes):
    """Locate the tests inside each named input, including uses through definitions."""
    yield from prior_inputs(records, scopes)
    interest = {"BUMask", "BUCoeff", "BORepeat", "BMvPick", "BUIndependent", "BUFree",
                "BYyChecks", "BYyHit", "BOThin", "BOFades", "BUClaim", "BUBSD", "BUStep",
                "BZaOne", "BZaAll", "BZaMarks", "BZaEdge", "BZaLast", "BZaPower",
                "BZaSum", "BZaFour", "BZaPair", "BZaTrace", "BZaOrbit", "BZaFourth",
                "BYzTrace", "BCuList"}
    path = {"mask": {"BUMask"}, "path": {"BORepeat", "BUCoeff"}}
    observation = {"mask": {"BUMask"}, "ab": {"BUCoeff"}}
    moment = {"read": {"BZaSum", "BZaPower", "BZaTrace"}}
    expected = {
        "bza_trace": {"trace": {"BYzTrace"}},
        "bza_spread": moment,
        "bza_upper": moment,
        "bza_unpaired": {"miss": {"BZaPair"}, "read": {"BZaSum", "BZaFour"}},
        "bza_four": {"col": {"BZaFourth"}},
        "bza_orbit": {"orbit": {"BZaOrbit"}, "left": {"BZaTrace"}, "right": {"BZaTrace"}},
        "bza_pay": {"initial": {"BZaTrace"}, "read": {"BZaPower", "BZaTrace"}},
        "bza_cost": {"initial": {"BZaTrace"}, **moment},
        "bza_reduce": {},
        "bza_axis": observation,
        "bza_axis_four": observation,
        "bza_quartic": observation,
        "bza_save": {"mask": {"BUMask"}},
        "bza_last_prime": {},
        "bza_last_unique": {"left": {"BZaLast"}, "right": {"BZaLast"}},
        "bza_eventually": {},
        "bza_pick": {**path, "pick": {"BMvPick", "BUCoeff", "BORepeat"}},
        "bza_uniform": {**path, "thin": {"BOThin"}},
        "bza_tests": path,
        "bza_marks": {**path, "all": {"BZaAll", "BUCoeff", "BORepeat"}},
        "bza_meet": path,
        "bza_edge": {**path, "first": {"BCuList"}, "second": {"BCuList"}},
        "bza_locked": path,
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


def matched_inputs(records):
    """Compare complete kernel argument records before comparing conclusions."""
    for names in (("byy_rank", "byy_together", "bza_meet", "bza_locked"),
                  ("byy_match", "bza_edge")):
        inputs = records[NS+names[0]]
        for name in names[1:]:
            require(inputs == records[NS+name], "Different recorded inputs in " + name)
        print("Identical recorded inputs", *names, "|", *(a[0] for a in inputs))
    base = records[NS+"bza_tests"]
    require(base[-1][0] == "path" and records[NS+"bza_pick"][:-1] == base,
            "Check the actual prime pick before the square test")
    thin = records[NS+"bza_uniform"]
    pos = next(i for i, arg in enumerate(thin) if arg[0] == "thin")
    require(thin[:pos] == [arg for arg in base if arg[0] != "nh"],
            "Check the same row before the all-prime test")
    print("Matched inputs through path | bza_tests and bza_pick require nh. bza_uniform omits nh.")


def origins(rows, scopes):
    for name in ("BYxMeet", "BYxClear", "BYxUniform", "BYyHit", "BYyFit",
                 "BYzCore", "BYzOne", "BYzAll", "BZaCore", "BZaOne", "BZaAll",
                 "BZaLast", "BZaEdge"):
        require(not scopes[name] & {"BUPoint", "BUIndependent", "BUFree", "BOFades", "BOThin"},
                "Tests embedded in " + name)
    for name in ("BYzMarks", "BZaMarks"):
        require({"BUPoint", "BCuList", "BYyHit", "BMvRead"} <= scopes[name] and
                not scopes[name] & {"BUIndependent", "BUFree", "BOFades", "BOThin"},
                "Check the list and hit requirements in " + name)
    require({"BUCoeff", "BORepeat", "BYzTrace", "BYzEqual"} <= scopes["byz_core"],
            "Missing earlier prime comparison on the selected datum")
    require({"BZaCore", "BUCoeff", "BUMask", "BZaSum", "BZaPower", "BZaTrace",
             "BZaPair", "BZaFour", "BYzRoot"} <= scopes["bza_direct"],
            "Missing fourth moment or coefficient comparison on the selected datum")
    for name in ("bza_spread", "bza_upper", "bza_unpaired", "bza_orbit"):
        require(not scopes[name] & {"BUCoeff", "BUMask", "BORepeat", "BUIndependent", "BOFades"},
                "Unexpected equation restriction in " + name)
    for prefix in ("BYz", "BZa"):
        require(not scopes[prefix.lower()+"_tests"] & {"BUIndependent", "BUFree", "BUAdvance"},
                "Independence used in the omission tests")
        require({"BUIndependent", "BOFades", "BUCoeff", "BYyChecks", prefix+"Marks"}
                <= scopes[prefix.lower()+"_meet"], "Recheck the marked comparison")
        require(not scopes[prefix+"Joint"] & {"BUBSD", "BUClaim", "BUStep"},
                "New direct rank claim in the joint conclusion")
    require({"BZaLast", "BYyHit", "BMvRead", "BEBox"} <= scopes["BZaEdge"],
            "Missing largest-prime constraint")
    require({"BZaEdge", "BYySub", "BVPick", "BUIndependent", "BOFades", "BUCoeff"}
            <= scopes["bza_locked"], "Recheck the same-prime test under every replacement")
    for name, deps in DIRECT.items():
        for dep in deps:
            require(qualified(dep) in rows[NS+name][3], "Check supplier " + dep)
        print("Direct proof suppliers", name, *deps)
    print("Earlier A=0 scope | byz_square bounds a² by 12p. bza_axis extends this to A zero modulo p.")
    print("Fourth moment | bza_unpaired cancels tuples without a pairing on the full coefficient grid.")
    print("Fourth moment | bza_upper bounds the sum of fourth powers over all four labels by 3p⁶.")
    print("Every A and B | bza_quartic bounds a⁴ by 48p³ for the actual retained coefficient.")
    print("Prime quantifiers | bza_save fixes the scale and cutoff before p and the coefficient.")
    print("One prime | BZaOne fixes precision and exclusion before the cutoff. The prime can vary with n.")
    print("Every prime | BZaAll fixes its cutoff before n and p, including p > n. The mask becomes p·h.")
    print("Shared row | BZaMarks fixes a cutoff before n, the split, lists and prime. It requires BYyHit.")
    print("Largest prime | BZaLast depends only on n. It is unique up to SameRow and eventually avoids each fixed exclusion.")
    print("Fixed lists | BZaEdge requires a hit and a small marked total at that same prime for every late endpoint.")
    print("Replacements | bza_locked tests every allowed pair of replacements. Each pair may have its own cutoff.")
    print("Implication gap | bza_meet and bza_locked characterize independence AND fading on the same row.")
    print("Open at depth zero | This proof leaves BOThin for the actual BUCoeff unresolved.")
    print("Open at every successor | BUStep asks for BOThin on BODiv G exactly when BUAdvance holds.")
    print("Open in the new tests | Derive the bound from independence alone and the replacement checks from fading alone.")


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
             "BYyHit", "BYyChecks", "BYzOne", "BYzAll", "BYzMarks", "BYzCore", "BYzJoint", *FOUR_RULES}
    for name in ("BQtFace", "BYvCore", "BYvFace", "BYvJoint", "byv_span", "byv_extract", "byv_face",
                 "BYwCore", "BYwJoint", "byw_fixed", "byw_lift", "byw_tail", "byw_loss", "byw_support", "byw_all",
                 "byw_core", "BYwFace", "byw_face", "byw_extract", "byw_joint",
                 "byx_rank", "byx_uniform", "byx_tail", "BYxJoint", "byy_rank", "byy_together",
                 "byz_core", "byz_pick", "byz_uniform", "byz_tests", "byz_marks", "byz_meet", "BYzJoint",
                 *FOUR_STATEMENTS, "BZaJoint"):
        print("Expanded statement", name, *sorted(scopes[name] & focus))
    # These earlier source clauses are pinned by check_predecessors.
    for test in (initial_tests(rows), advancement(scopes)):
        for record in test:
            print(*record)
    for left in ("BUIndependent", "BUFree", "BUAdvance", "BXqSupply", "BYuMeet", "BQtFace"):
        for right in ("BOThin", "BOFades", "BYzOne", "BYzAll", "BYzMarks", "BZaOne", "BZaAll", "BZaMarks",
                      "BZaEdge", "BOTotal", "BEAfter", "BYqBoth", "BYqPay", "BYwAll", "BYwCross"):
            joint = frontier(scopes, left, right)
            print("Innermost", left, right, len(joint), *sorted(joint))
    records = {r[0]: r[1] for r in json.loads(gzip.decompress((SAVED / "kernel.json.gz").read_bytes()))[1]}
    matched_inputs(records)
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
                 "byz_bound", "byz_square", "byz_core", "byz_pick", "byz_uniform", "byz_tests",
                 "byz_marks", "byz_meet", "byz_joint",
                 *FOUR_STATEMENTS, "bza_direct", "bza_return"):
        for target in ("BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BOThin", "BOFades", "BUBSD"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    require("byy_together" in original and "byy_rank" not in original, "Recheck the combined test")
    print("The BYy rank test uses G at the prime endpoint, independent of the growth verdict.")
    print("byy_together tests the conjunction on that same marked row. It leaves both implications open.")
    require({"BYzJoint", "byz_meet", "byz_joint"} <= original and
            {"byz_tests", "byz_core"}.isdisjoint(original), "Check the scope of the column statements")
    require({"BZaJoint", "bza_meet", "bza_locked", "bza_joint"} <= original and
            {"bza_edge", "bza_tests", "bza_direct"}.isdisjoint(original),
            "Check the scope of the four-column statements")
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
        if name in selected or name in rules or location.startswith(("bsd-exchange/", "bsd-cross-difference/", "bsd-column-pairs/", "bsd-four-columns/")):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
