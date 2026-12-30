"""Review moving prime supports, failure witnesses and the joint rank tests.

Keep source clauses, expanded statements, elaborated inputs and proof
references separate. A search by literal row names can miss renamed
binders and does not decide what follows from the datum.
"""
import gzip
import json
import re

from check_moving_support import CORE_ENTRY, DIRECT, ENTRY, NS, SAVED, points, qualified, require
from review_four_columns import (
    read_sources, COLUMN_RULES, FOUR_RULES, FOUR_STATEMENTS, column_inputs as prior_inputs,
    matched_inputs as prior_matched_inputs,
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
               "BMvPair", "BYdFlat", "BYdRecover", *COLUMN_RULES, *FOUR_RULES, *SUPPORT_RULES]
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


# The full signatures make changed cutoffs, hidden assumptions and
# replacements of the signed total visible to the source review.
SUPPORT_RULES = {
    "BZbJoint": (
        "def BZbJoint (Q : X → X → Prop) (e o : X) : Prop :=",
        "∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →",
        "∀ k G, BORepeat Q e o (BUCoeff Q e o A B h) k G →",
        "(BBGrowth Q e o G ∧ BBNegligible Q e o G ∧ BCrSmall Q e o G) ∧",
        "(∀ n, rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →",
        "∃ a x s u y t v c d q, rc_count Q e o a ∧ IntrinsicSum Q a e n ∧",
        "BOTotal Q e o G n x ∧",
        "BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s ∧",
        "IntrinsicSum Q x s u ∧ BOTotal Q e o (BODiv Q e o G) n y ∧",
        "BOScan Q e o (BLRest Q e o (BODiv Q e o G) (BLWeight Q e o (BODiv Q e o G)) n) o a t ∧",
        "IntrinsicSum Q y t v ∧ BLWeight Q e o G n c ∧ BLWeight Q e o (BODiv Q e o G) n d ∧",
        "BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q ∧",
        "IntrinsicSum Q d q c ∧ IntrinsicSum Q u q v) ∧",
        "(∀ r, rc_count Q e o r →",
        "∃ g, rc_count Q e o g ∧ ¬ SameRow Q g o ∧ ∀ n q,",
        "rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →",
        "BSpAvoid Q e o g n → BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q →",
        "Within Q e o e q ∧ (CountPrime Q e o n → SameRow Q q e) ∧",
        "(¬ CountPrime Q e o n → ∀ l, IntrinsicSum Q e r l → Within Q e o l q)) ∧",
        "(∀ r, rc_count Q e o r → ¬ SameRow Q r o →",
        "(BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZbWindow Q e o r G) ∧",
        "∀ g, rc_count Q e o g →",
        "(BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZbEvery Q e o G r g) ∧",
        "(BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZbSome Q e o G r g)) ∧",
        "(∀ m n r t s, BZbLeast Q e o m n r t G → BZbLeast Q e o m n r s G → SameRow Q t s) ∧",
        "(∀ r F, BZbMarks Q e o A B h r F G →",
        "∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r →",
        "∃ c d, BARead Q e o A B p F c d ∧",
        "(∀ x, BLWeight Q e o G p x → SameRow Q x c) ∧",
        "∀ a s u z t, rc_count Q e o a → IntrinsicSum Q a e p →",
        "BOTotal Q e o G p u →",
        "BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) p) o a s →",
        "BOTotal Q e o (BLIndex Q) p z → IntrinsicSum Q s c t → IntrinsicSum Q u t z) ∧",
        "(∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →",
        "(BUIndependent Q e o A B k ↔",
        "∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧",
        "∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →",
        "∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧",
        "BZbMarks Q e o A B h r (fun x y => I x y ∨ J x y) G ∧ BZbLate Q e o r G)) ∧",
        "(∀ i j C H' F R, BVPick Q e o A B i C F → BVPick Q e o A B j H' R →",
        "¬ SameRow Q j o → IntrinsicSum Q i j k →",
        "¬ ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧",
        "∀ U J, BYySub Q e o A B j H' R U J →",
        "BZbMarks Q e o A B h r (fun x y => F x y ∨ J x y) G)",
    ),
    "BZbResult": (
        "def BZbResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=",
        "BZaResult Q e o K L ∧ BZbCore Q e o ∧ BZbJoint Q e o",
    ),
    "BZbWindow": (
        "def BZbWindow (Q : X → X → Prop) (e o r : X) (G : X → X → Prop) : Prop :=",
        "∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧",
        "∀ n a c d s z x y v, rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →",
        "Within Q e o b n →",
        "(∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p r) →",
        "BLWeight Q e o G n c → rc_count Q e o c → Within Q e o k c →",
        "am_mul Q e o k c d → Within Q e o d v → rc_count Q e o a → IntrinsicSum Q a e n →",
        "BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s →",
        "BOTotal Q e o (BLIndex Q) n z → IntrinsicSum Q s x z →",
        "am_mul Q e o k x y → am_mul Q e o n n v → Box Q e o y v",
    ),
    "BFsKeep": (
        "def BFsKeep (Q : X → X → Prop) (o : X) (C : X → Prop)",
        "(F : X → X → Prop) (n x : X) : Prop :=",
        "(C n ∧ F n x) ∨ (¬ C n ∧ SameRow Q x o)",
    ),
    "BFsInside": (
        "def BFsInside (Q : X → X → Prop) (e o t n : X) : Prop :=",
        "∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p t",
    ),
    "BZbBand": (
        "def BZbBand (Q : X → X → Prop) (e o k r d b : X) (G : X → X → Prop) : Prop :=",
        "∀ n x, rc_count Q e o n → ¬ SameRow Q n o → BOTotal Q e o G n x →",
        "BEBox Q e o k r n x ∧ (Within Q e o b n → BEBox Q e o k d n x)",
    ),
    "BZbStep": (
        "def BZbStep (Q : X → X → Prop) (e o u : X) (F G : X → X → Prop) : Prop :=",
        "∀ k r s d j b, rc_count Q e o k → rc_count Q e o r → rc_count Q e o d →",
        "IntrinsicSum Q r e s → IntrinsicSum Q d e j → Within Q e o s u →",
        "BZbBand Q e o k r d b G → BZbBand Q e o k s j b F",
    ),
    "BZbAt": (
        "def BZbAt (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (j t m b : X) : Prop :=",
        "∀ a z, CountLength Q e o a j → am_mul Q e o t a z →",
        "BZbBand Q e o m b e b (BFsKeep Q o (BFsInside Q e o z) G)",
    ),
    "BZbFixed": (
        "def BZbFixed (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (j : X) : Prop :=",
        "∀ t m, rc_count Q e o t → ¬ SameRow Q t o → rc_count Q e o m → ¬ SameRow Q m o →",
        "∃ b, rc_count Q e o b ∧ BZbAt Q e o G j t m b",
    ),
    "BZbUniform": (
        "def BZbUniform (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (t g : X) : Prop :=",
        "∀ m, rc_count Q e o m → ¬ SameRow Q m o →",
        "∃ b, rc_count Q e o b ∧ ∀ j, rc_count Q e o j → Within Q e o j g → BZbAt Q e o G j t m b",
    ),
    "BZbSplit": (
        "def BZbSplit (Q : X → X → Prop) (e o t n : X) (G : X → X → Prop) : Prop :=",
        "(∃ x u v, BOTotal Q e o G n x ∧",
        "BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n u ∧",
        "BOTotal Q e o (BFsKeep Q o (fun a => ¬ BFsInside Q e o t a) G) n v) ∧",
        "∀ x u v, BOTotal Q e o G n x →",
        "BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n u →",
        "BOTotal Q e o (BFsKeep Q o (fun a => ¬ BFsInside Q e o t a) G) n v →",
        "IntrinsicSum Q u v x ∧ ∀ m j, rc_count Q e o m → IntrinsicSum Q m m j →",
        "BEBox Q e o j e n u →",
        "(BEBox Q e o j e n x → BEBox Q e o m e n v) ∧",
        "(BEBox Q e o j e n v → BEBox Q e o m e n x)",
    ),
    "BZbLeast": (
        "def BZbLeast (Q : X → X → Prop) (e o m n h t : X) (G : X → X → Prop) : Prop :=",
        "rc_count Q e o t ∧ ¬ SameRow Q t o ∧",
        "(∃ u x, am_mul Q e o h t u ∧",
        "BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x ∧ ¬ BEBox Q e o m e n x) ∧",
        "∀ s v y, rc_count Q e o s → ¬ SameRow Q s o → Smaller Q e o s t →",
        "am_mul Q e o h s v → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y →",
        "BEBox Q e o m e n y",
    ),
    "BZbLoss": (
        "def BZbLoss (Q : X → X → Prop) (e o m n h t u x k : X) (G : X → X → Prop) : Prop :=",
        "∀ p, CountPrime Q e o p → CountDvd Q e o p t →",
        "Within Q e o p n ∧ ¬ CountDvd Q e o p h ∧",
        "∀ a v, rc_count Q e o a → am_mul Q e o p a t → am_mul Q e o h a v →",
        "¬ CountDvd Q e o p a ∧ ¬ CountDvd Q e o p v ∧ am_mul Q e o p v u ∧",
        "∃ y z l, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y ∧",
        "BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)",
        "(BFsKeep Q o (BFsInside Q e o u) G)) n z ∧",
        "IntrinsicSum Q y z x ∧ BEBox Q e o m e n y ∧",
        "am_mul Q e o k z l ∧ Smaller Q e o o l",
    ),
    "BZbFailure": (
        "def BZbFailure (Q : X → X → Prop) (e o m n r g : X) (G : X → X → Prop) : Prop :=",
        "∃ t j u x k d b, BZbLeast Q e o m n r t G ∧ CountLength Q e o t j ∧ Smaller Q e o g j ∧",
        "am_mul Q e o r t u ∧ BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x ∧",
        "¬ BEBox Q e o m e n x ∧ (SameRow Q k m ∨ IntrinsicSum Q m k o) ∧",
        "am_mul Q e o k x d ∧ am_mul Q e o n n b ∧ Smaller Q e o b d ∧",
        "BZbLoss Q e o m n r t u x k G",
    ),
    "BZbStride": (
        "def BZbStride (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=",
        "∀ p u n d a z, CountPrime Q e o p → rc_count Q e o u → CountDvd Q e o p u →",
        "rc_count Q e o n → am_mul Q e o p p d → Smaller Q e o n d → G p a →",
        "BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)",
        "(BFsKeep Q o (BFsInside Q e o u) G)) n z →",
        "∃ y, BKAt Q e o (BFsKeep Q o (BFsInside Q e o u) G) n p y ∧ am_mul Q e o a y z",
    ),
    "BZbLate": (
        "def BZbLate (Q : X → X → Prop) (e o r : X) (G : X → X → Prop) : Prop :=",
        "∀ g m, rc_count Q e o g → rc_count Q e o m → ¬ SameRow Q m o →",
        "∃ b, rc_count Q e o b ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →",
        "BOTotal Q e o G n x → ¬ BEBox Q e o m e n x → BZbFailure Q e o m n r g G",
    ),
    "BZbCore": (
        "def BZbCore (Q : X → X → Prop) (e o : X) : Prop :=",
        "∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →",
        "∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →",
        "(∀ t n, rc_count Q e o t → rc_count Q e o n → BZbSplit Q e o t n G) ∧",
        "BZbStride Q e o G ∧",
        "∀ r, rc_count Q e o r → ¬ SameRow Q r o →",
        "(∀ g, rc_count Q e o g → BZbUniform Q e o G r g) ∧ BZbLate Q e o r G",
    ),
    "BZbEvery": (
        "def BZbEvery (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r g : X) : Prop :=",
        "∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧",
        "∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →",
        "∀ j a z v, rc_count Q e o j → Within Q e o j g → CountLength Q e o a j →",
        "am_mul Q e o r a z →",
        "BOTotal Q e o (BFsKeep Q o (fun d => ¬ BFsInside Q e o z d) G) n v →",
        "BEBox Q e o m e n v",
    ),
    "BZbSome": (
        "def BZbSome (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r g : X) : Prop :=",
        "∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧",
        "∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →",
        "∃ j a z v, rc_count Q e o j ∧ Within Q e o j g ∧ CountLength Q e o a j ∧",
        "am_mul Q e o r a z ∧",
        "BOTotal Q e o (BFsKeep Q o (fun d => ¬ BFsInside Q e o z d) G) n v ∧",
        "BEBox Q e o m e n v",
    ),
    "BZbMarks": (
        "def BZbMarks (Q : X → X → Prop) (e o A B h r : X) (F G : X → X → Prop) : Prop :=",
        "∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r →",
        "¬ CountDvd Q e o p h ∧",
        "∃ c d a, BARead Q e o A B p F c d ∧ G p a ∧ IntrinsicSum Q c a p ∧",
        "∀ u n b z, rc_count Q e o u → CountDvd Q e o p u → rc_count Q e o n →",
        "am_mul Q e o p p b → Smaller Q e o n b →",
        "BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)",
        "(BFsKeep Q o (BFsInside Q e o u) G)) n z →",
        "∃ y, BKAt Q e o (BFsKeep Q o (BFsInside Q e o u) G) n p y ∧ am_mul Q e o a y z",
    ),
}


SUPPORT_STATEMENTS = {
    "bzb_joint": (
        "theorem bzb_joint (w : rw_marked Q e o f M D P) : BZbJoint Q e o"
    ),
    "bzb_jump_read": (
        "theorem bzb_jump_read (w : rw_marked Q e o f M D P) "
        "(data : BOData Q e o F) (one : F e e) "
        "(hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e) "
        "(ha : rc_count Q e o a) (an' : IntrinsicSum Q a e n) "
        "(index : BOTotal Q e o (BLIndex Q) n z) : "
        "∃ x s u c, BOTotal Q e o F n x ∧ "
        "BOScan Q e o (BLRest Q e o F (BLWeight Q e o F) n) o a s ∧ "
        "IntrinsicSum Q x s u ∧ BLWeight Q e o F n c ∧ IntrinsicSum Q u c z"
    ),
    "bzb_jump": (
        "theorem bzb_jump (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) "
        "(hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e) : "
        "∃ a x s u y t v c d q, rc_count Q e o a ∧ IntrinsicSum Q a e n ∧ "
        "BOTotal Q e o G n x ∧ "
        "BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s ∧ "
        "IntrinsicSum Q x s u ∧ BOTotal Q e o (BODiv Q e o G) n y ∧ "
        "BOScan Q e o (BLRest Q e o (BODiv Q e o G) (BLWeight Q e o (BODiv Q e o G)) n) o a t ∧ "
        "IntrinsicSum Q y t v ∧ BLWeight Q e o G n c ∧ BLWeight Q e o (BODiv Q e o G) n d ∧ "
        "BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q ∧ "
        "IntrinsicSum Q d q c ∧ IntrinsicSum Q u q v"
    ),
    "bzb_jump_term": (
        "theorem bzb_jump_term (w : rw_marked Q e o f M D P) "
        "(data : BOData Q e o F) (hp : CountPrime Q e o p) "
        "(pn : CountDvd Q e o p n) (px : F p x) "
        "(pos : ∀ j v, rc_count Q e o j → ¬ SameRow Q j o → "
        "CountDvd Q e o j n → F j v → rc_count Q e o v) "
        "(scan : BOScan Q e o F n a q) (pa : Within Q e o p a) : Within Q e o x q"
    ),
    "bzb_jump_low": (
        "theorem bzb_jump_low (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) "
        "(hr : rc_count Q e o r) : "
        "∃ g, rc_count Q e o g ∧ ¬ SameRow Q g o ∧ ∀ n q, "
        "rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e → "
        "BSpAvoid Q e o g n → BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q → "
        "Within Q e o e q ∧ (CountPrime Q e o n → SameRow Q q e) ∧ "
        "(¬ CountPrime Q e o n → ∀ l, IntrinsicSum Q e r l → Within Q e o l q)"
    ),
    "bzb_rate": (
        "theorem bzb_rate (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) "
        "(nh : ¬ SameRow Q h o) (hr : rc_count Q e o r) : "
        "BVOutside Q e o (fun p => BBRate Q e o p r G)"
    ),
    "bzb_growth": (
        "theorem bzb_growth (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) : "
        "BBGrowth Q e o G"
    ),
    "bzb_nonunit": (
        "theorem bzb_nonunit (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) : "
        "BBGrowth Q e o G ∧ BBNegligible Q e o G ∧ BCrSmall Q e o G"
    ),
    "bzb_pole_pick": (
        "theorem bzb_pole_pick (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(second : BVPick Q e o A B j H' R) (nj : ¬ SameRow Q j o) "
        "(ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) : "
        "∃ U J l H, BYySub Q e o A B j H' R U J ∧ "
        "IntrinsicSum Q l e j ∧ BCuList Q e o A B l H ∧ "
        "∀ p, CountPrime Q e o p → CountDvd Q e o p t → "
        "∀ s, BVMarked Q e o p J s ↔ BVMarked Q e o p H s"
    ),
    "bzb_pole_read": (
        "theorem bzb_pole_read "
        "(un : ∀ x y, I x y ↔ F x y ∨ H x y) "
        "(same : ∀ s, BVMarked Q e o p R s ↔ BVMarked Q e o p H s) "
        "(read : BARead Q e o A B p I c d) : "
        "BARead Q e o A B p (fun x y => F x y ∨ R x y) c d"
    ),
    "bzb_pole": (
        "theorem bzb_pole (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) "
        "(mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) k G) "
        "(first : BVPick Q e o A B i C F) (second : BVPick Q e o A B j H' R) "
        "(nj : ¬ SameRow Q j o) (sum : IntrinsicSum Q i j k) "
        "(ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) : "
        "∃ U J, BYySub Q e o A B j H' R U J ∧ "
        "∀ r, rc_count Q e o r → BZbMarks Q e o A B h r (fun x y => F x y ∨ J x y) G → "
        "∀ p, CountPrime Q e o p → CountDvd Q e o p t → CountDvd Q e o p r"
    ),
    "bzb_no_common": (
        "theorem bzb_no_common (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) k G) "
        "(first : BVPick Q e o A B i C F) (second : BVPick Q e o A B j H' R) "
        "(nj : ¬ SameRow Q j o) (sum : IntrinsicSum Q i j k) : "
        "¬ ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ "
        "∀ U J, BYySub Q e o A B j H' R U J → "
        "BZbMarks Q e o A B h r (fun x y => F x y ∨ J x y) G"
    ),
    "bzb_same": (
        "theorem bzb_same (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) "
        "(marks : BZbMarks Q e o A B h r F G) : "
        "∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r → "
        "∃ c d, BARead Q e o A B p F c d ∧ "
        "(∀ x, BLWeight Q e o G p x → SameRow Q x c) ∧ "
        "∀ a s u z t, rc_count Q e o a → IntrinsicSum Q a e p → "
        "BOTotal Q e o G p u → "
        "BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) p) o a s → "
        "BOTotal Q e o (BLIndex Q) p z → IntrinsicSum Q s c t → IntrinsicSum Q u t z"
    ),
    "bzb_unique": (
        "theorem bzb_unique (w : rw_marked Q e o f M D P) "
        "(left : BZbLeast Q e o m n r t G) (right : BZbLeast Q e o m n r s G) : "
        "SameRow Q t s"
    ),
    "bzb_avoid": (
        "theorem bzb_avoid (w : rw_marked Q e o f M D P) "
        "(hr : rc_count Q e o r) (hg : rc_count Q e o g) (rg : am_mul Q e o r g t) "
        "(con : CongruentCount Q e o t n e) : "
        "(∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p r) ∧ "
        "(∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p g)"
    ),
    "bzb_window": (
        "theorem bzb_window (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) "
        "(hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) : "
        "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZbWindow Q e o r G"
    ),
    "bzb_model": (
        "theorem bzb_model : "
        "∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop), "
        "Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ BZbResult Q e o K L ∧ "
        "hs_member K L (BZbResult Q e o K L)"
    ),
    "bzb_peel": (
        "theorem bzb_peel (w : rw_marked Q e o f M D P) (hi : rc_count Q e o i) "
        "(ij : IntrinsicSum Q i e j) (len : CountLength Q e o t j) : "
        "∃ p a, CountPrime Q e o p ∧ CountLength Q e o a i ∧ am_mul Q e o p a t"
    ),
    "bzb_length_zero": (
        "theorem bzb_length_zero (w : rw_marked Q e o f M D P) (jo : SameRow Q j o) "
        "(len : CountLength Q e o t j) : SameRow Q t e"
    ),
    "bzb_finite": (
        "theorem bzb_finite (w : rw_marked Q e o f M D P) (hN : rc_count Q e o N) "
        "(test : ∀ p, CountPrime Q e o p → ∃ a, rc_count Q e o a ∧ "
        "∀ q b, CountPrime Q e o q → SameRow Q p q → Within Q e o a b → R q b) : "
        "∃ b, rc_count Q e o b ∧ ∀ p, CountPrime Q e o p → Within Q e o p N → R p b"
    ),
    "bzb_move": (
        "theorem bzb_move (w : rw_marked Q e o f M D P) "
        "(data : BOData Q e o F) (out : BOData Q e o G) "
        "(agree : BOAgree Q e o F G) (band : BZbBand Q e o k r d b G) : "
        "BZbBand Q e o k r d b F"
    ),
    "bzb_relax": (
        "theorem bzb_relax (w : rw_marked Q e o f M D P) "
        "(rs : Within Q e o r s) (bt : Within Q e o b t) "
        "(band : BZbBand Q e o k r d b F) : BZbBand Q e o k s d t F"
    ),
    "bzb_scale": (
        "theorem bzb_scale (w : rw_marked Q e o f M D P) (data : BOData Q e o F) "
        "(hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hm : rc_count Q e o m) "
        "(hr : rc_count Q e o r) (lm : am_mul Q e o l m k) "
        "(band : BZbBand Q e o k r l b F) : BZbBand Q e o m r e b F"
    ),
    "bzb_restore": (
        "theorem bzb_restore (w : rw_marked Q e o f M D P) "
        "(out : BOData Q e o G) (hu : rc_count Q e o u) "
        "(cost : ∀ k n x t, rc_count Q e o k → rc_count Q e o n → ¬ SameRow Q n o → "
        "(∀ i y, rc_count Q e o i → Smaller Q e o i n → "
        "BOTotal Q e o F i y → BEBox Q e o k u i y) → "
        "BOTotal Q e o F n x → BOTotal Q e o G n t → "
        "∃ y, IntrinsicSum Q t y x ∧ BEBox Q e o k e n y) : "
        "BZbStep Q e o u F G"
    ),
    "bzb_filter": (
        "theorem bzb_filter (w : rw_marked Q e o f M D P) "
        "(data : BOData Q e o F) (out : BOData Q e o G) "
        "(hp : CountPrime Q e o p) (ha : Whole Q e o a) (rel : BEFilter Q e o p a F G) "
        "(hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v) "
        "(hu : rc_count Q e o u) (uv : am_mul Q e o u v x) (save : Within Q e o x p) : "
        "BZbStep Q e o u F G"
    ),
    "bzb_diff": (
        "theorem bzb_diff (w : rw_marked Q e o f M D P) "
        "(data : BOData Q e o F) (out : BOData Q e o G) "
        "(hp : CountPrime Q e o p) (rel : BSpDiff Q e o p F G) "
        "(hu : rc_count Q e o u) (up : Within Q e o u p) : BZbStep Q e o u F G"
    ),
    "bzb_walk_start": (
        "theorem bzb_walk_start (w : rw_marked Q e o f M D P) "
        "(src : BOData Q e o F) (hp : CountPrime Q e o p) "
        "(ok : BFsTest Q e o C) (stable : BFsStable Q e o p C) "
        "(rel : BEFilter Q e o p a F (BSpCut Q e o p F)) "
        "(hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v) "
        "(hu : rc_count Q e o u) (uv : am_mul Q e o u v x) (save : Within Q e o x p) "
        "(left : BORepeat Q e o F i G) (right : BORepeat Q e o (BSpCut Q e o p F) i H) : "
        "BZbStep Q e o u (BFsKeep Q o C G) (BFsKeep Q o C H)"
    ),
    "bzb_walk": (
        "theorem bzb_walk (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) "
        "(hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) "
        "(ok : BFsTest Q e o C) (stable : BFsStable Q e o p C) "
        "(pa : BUCoeff Q e o A B h p a) "
        "(hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v) "
        "(hu : rc_count Q e o u) (up : Within Q e o u p) "
        "(uv : am_mul Q e o u v x) (save : Within Q e o x p) "
        "(hk : rc_count Q e o k) (hr : rc_count Q e o r) (hd : rc_count Q e o d) "
        "(ri : IntrinsicSum Q r i t) (dj : IntrinsicSum Q d i j) "
        "(se : IntrinsicSum Q t e s) (lt : IntrinsicSum Q j e l) (su : Within Q e o s u) "
        "(band : BZbBand Q e o k r d b (BFsKeep Q o C (BSpCut Q e o p G))) : "
        "BZbBand Q e o k s l b (BFsKeep Q o C G)"
    ),
    "bzb_support": (
        "theorem bzb_support (w : rw_marked Q e o f M D P) (data : BOData Q e o G) "
        "(ht : rc_count Q e o t) (tz : SameRow Q t z) "
        "(band : BZbBand Q e o k r d b (BFsKeep Q o (BFsInside Q e o t) G)) : "
        "BZbBand Q e o k r d b (BFsKeep Q o (BFsInside Q e o z) G)"
    ),
    "bzb_base": (
        "theorem bzb_base (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) "
        "(jo : SameRow Q j o) : BZbFixed Q e o G j"
    ),
    "bzb_small": (
        "theorem bzb_small (w : rw_marked Q e o f M D P) (prior : BZbFixed Q e o G j) "
        "(ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) "
        "(hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hN : rc_count Q e o N) : "
        "∃ b, rc_count Q e o b ∧ ∀ p, CountPrime Q e o p → Within Q e o p N → "
        "∀ a y z, CountLength Q e o a j → am_mul Q e o p a y → am_mul Q e o t y z → "
        "BZbBand Q e o m b e b (BFsKeep Q o (BFsInside Q e o z) G)"
    ),
    "bzb_large": (
        "theorem bzb_large (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) "
        "(hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) "
        "(hy : rc_count Q e o y) (py : am_mul Q e o p y z) "
        "(pa : BUCoeff Q e o A B h p a) "
        "(hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v) "
        "(hs : rc_count Q e o s) (sp : Within Q e o s p) "
        "(sv : am_mul Q e o s v x) (save : Within Q e o x p) "
        "(hk : rc_count Q e o k) (hr : rc_count Q e o r) "
        "(ri : IntrinsicSum Q r i t) (ej : IntrinsicSum Q e i j) "
        "(se : IntrinsicSum Q t e s) (jl : IntrinsicSum Q j e l) "
        "(band : BZbBand Q e o k r e b (BFsKeep Q o (BFsInside Q e o y) G)) : "
        "BZbBand Q e o k s l b (BFsKeep Q o (BFsInside Q e o z) G)"
    ),
    "bzb_above": (
        "theorem bzb_above (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) "
        "(prior : BZbFixed Q e o G g) "
        "(ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) "
        "(hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) : "
        "∃ N b, rc_count Q e o N ∧ rc_count Q e o b ∧ "
        "∀ p, CountPrime Q e o p → Smaller Q e o N p → "
        "∀ a y z, CountLength Q e o a g → am_mul Q e o p a y → am_mul Q e o t y z → "
        "BZbBand Q e o m b e b (BFsKeep Q o (BFsInside Q e o z) G)"
    ),
    "bzb_fixed": (
        "theorem bzb_fixed (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) "
        "(hg : rc_count Q e o g) : BZbFixed Q e o G g"
    ),
    "bzb_uniform": (
        "theorem bzb_uniform (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) "
        "(ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) "
        "(hg : rc_count Q e o g) : BZbUniform Q e o G t g"
    ),
    "bzb_split": (
        "theorem bzb_split (w : rw_marked Q e o f M D P) (data : BOData Q e o G) "
        "(ht : rc_count Q e o t) (hn : rc_count Q e o n) : BZbSplit Q e o t n G"
    ),
    "bzb_same_scan": (
        "theorem bzb_same_scan (w : rw_marked Q e o f M D P) (st : SameRow Q s t) "
        "(read : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o s) G) n x) : "
        "BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x"
    ),
    "bzb_search": (
        "theorem bzb_search (w : rw_marked Q e o f M D P) (data : BOData Q e o G) "
        "(hm : rc_count Q e o m) (hh : rc_count Q e o h) "
        "(hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hN : rc_count Q e o N) : "
        "(∃ t, BZbLeast Q e o m n h t G) ∨ "
        "∀ s v y, rc_count Q e o s → ¬ SameRow Q s o → Within Q e o s N → "
        "am_mul Q e o h s v → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y → "
        "BEBox Q e o m e n y"
    ),
    "bzb_least": (
        "theorem bzb_least (w : rw_marked Q e o f M D P) (data : BOData Q e o G) "
        "(hm : rc_count Q e o m) (hh : rc_count Q e o h) "
        "(hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) "
        "(read : BOTotal Q e o G n x) (miss : ¬ BEBox Q e o m e n x) : "
        "∃ t, BZbLeast Q e o m n h t G"
    ),
    "bzb_needed": (
        "theorem bzb_needed (w : rw_marked Q e o f M D P) "
        "(hn : rc_count Q e o n) (hh : rc_count Q e o h) "
        "(least : BZbLeast Q e o m n h t G) "
        "(ht : am_mul Q e o h t u) "
        "(obs : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x) "
        "(bad : ¬ BEBox Q e o m e n x) "
        "(hp : CountPrime Q e o p) (ha : rc_count Q e o a) "
        "(pa : am_mul Q e o p a t) (hv : am_mul Q e o h a v) : "
        "Within Q e o p n ∧ ¬ CountDvd Q e o p v ∧ am_mul Q e o p v u"
    ),
    "bzb_delete": (
        "theorem bzb_delete (w : rw_marked Q e o f M D P) (data : BOData Q e o G) "
        "(hp : CountPrime Q e o p) (hv : rc_count Q e o v) "
        "(pv : am_mul Q e o p v u) (fresh : ¬ CountDvd Q e o p v) "
        "(hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) "
        "(obs : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x) : "
        "∃ y z, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y ∧ "
        "BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p) "
        "(BFsKeep Q o (BFsInside Q e o u) G)) n z ∧ IntrinsicSum Q y z x"
    ),
    "bzb_sign": (
        "theorem bzb_sign (w : rw_marked Q e o f M D P) "
        "(hm : rc_count Q e o m) (hn : rc_count Q e o n) "
        "(hx : Whole Q e o x) (miss : ¬ BEBox Q e o m e n x) : "
        "∃ k u v, (SameRow Q k m ∨ IntrinsicSum Q m k o) ∧ "
        "am_mul Q e o k x u ∧ am_mul Q e o n n v ∧ Smaller Q e o v u ∧ "
        "∀ y z, Whole Q e o y → BEBox Q e o m e n y → IntrinsicSum Q y z x → "
        "∃ a, am_mul Q e o k z a ∧ Smaller Q e o o a"
    ),
    "bzb_loss": (
        "theorem bzb_loss (w : rw_marked Q e o f M D P) (data : BOData Q e o G) "
        "(hm : rc_count Q e o m) (hh : rc_count Q e o h) "
        "(hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) "
        "(least : BZbLeast Q e o m n h t G) "
        "(ht : am_mul Q e o h t u) "
        "(obs : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x) "
        "(bad : ¬ BEBox Q e o m e n x) : "
        "∃ k d b, (SameRow Q k m ∨ IntrinsicSum Q m k o) ∧ "
        "am_mul Q e o k x d ∧ am_mul Q e o n n b ∧ Smaller Q e o b d ∧ "
        "BZbLoss Q e o m n h t u x k G"
    ),
    "bzb_failure": (
        "theorem bzb_failure (w : rw_marked Q e o f M D P) (data : BOData Q e o G) "
        "(hr : rc_count Q e o r) (hg : rc_count Q e o g) "
        "(uniform : BZbUniform Q e o G r g) "
        "(hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) : "
        "∃ B, rc_count Q e o B ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o B n → "
        "BOTotal Q e o G n x → ¬ BEBox Q e o m e n x → BZbFailure Q e o m n r g G"
    ),
    "bzb_outer": (
        "theorem bzb_outer (w : rw_marked Q e o f M D P) "
        "(data : BOData Q e o G) (_one : G e e) (fac : BBFactors Q e o G) "
        "(hp : CountPrime Q e o p) (hu : rc_count Q e o u) (pu : CountDvd Q e o p u) "
        "(_hn : rc_count Q e o n) (pp : am_mul Q e o p p d) (high : Smaller Q e o n d) "
        "(pa : G p a) "
        "(lost : BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p) "
        "(BFsKeep Q o (BFsInside Q e o u) G)) n z) "
        "(stride : BKAt Q e o (BFsKeep Q o (BFsInside Q e o u) G) n p y) : "
        "am_mul Q e o a y z"
    ),
    "bzb_cells": (
        "theorem bzb_cells (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) k G) "
        "(hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) : "
        "BYyHit Q e o A B p k F G ↔ "
        "∃ c d a, BARead Q e o A B p F c d ∧ G p a ∧ IntrinsicSum Q c a p"
    ),
    "bzb_core": (
        "theorem bzb_core (w : rw_marked Q e o f M D P) : BZbCore Q e o"
    ),
    "bzb_outside": (
        "theorem bzb_outside (w : rw_marked Q e o f M D P) (data : BOData Q e o G) "
        "(hr : rc_count Q e o r) (hg : rc_count Q e o g) (uniform : BZbUniform Q e o G r g) : "
        "(BOThin Q e o G ↔ BZbEvery Q e o G r g) ∧ (BOThin Q e o G ↔ BZbSome Q e o G r g)"
    ),
    "bzb_together": (
        "theorem bzb_together (w : rw_marked Q e o f M D P) "
        "(hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) "
        "(path : BORepeat Q e o (BUCoeff Q e o A B h) k G) "
        "(hi : rc_count Q e o i) (hj : rc_count Q e o j) (sum : IntrinsicSum Q i j k) : "
        "(BUIndependent Q e o A B k ↔ "
        "∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧ "
        "∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J → "
        "∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ "
        "BZbMarks Q e o A B h r (fun x y => I x y ∨ J x y) G ∧ BZbLate Q e o r G)"
    ),
}


def restrictions():
    return {**earlier_restrictions(), **SUPPORT_RULES}


def check_order(name, definition, ordered):
    ordered_parts(name, definition, ordered)
    if name in SUPPORT_RULES:
        line = " ".join(definition.split())
        require(line[line.index("def "):] == " ".join(ordered),
                "Recheck binding in " + name + " including intervening clauses")


def joint_conclusions():
    return {**earlier_conclusions(), **SUPPORT_STATEMENTS}


def column_inputs(records, scopes):
    """Expand tests found inside each named argument of the new comparisons."""
    yield from prior_inputs(records, scopes)
    interest = {"BUMask", "BUCoeff", "BORepeat", "BUIndependent", "BUFree", "BUAdvance",
                "BOThin", "BOFades", "BUClaim", "BUBSD", "BUStep", "BOData", "BBFactors",
                "BKAt", "BFsKeep", "BFsInside", "BEBox", "BOTotal", "CountLength",
                "BYyHit", *SUPPORT_RULES}
    data = {"data": {"BOData"}}
    path = {"mask": {"BUMask"}, "path": {"BORepeat", "BUCoeff"}}
    part = {"BFsInside", "BFsKeep", "BOTotal"}
    at = {*part, "BEBox", "CountLength", "BZbAt", "BZbBand"}
    uniform = {**data, "uniform": {*at, "BZbUniform"}}
    expected = {
        "bzb_together": path,
        "bzb_cells": path,
        "bzb_base": path,
        "bzb_window": path,
        "bzb_growth": path,
        "bzb_nonunit": path,
        "bzb_jump": path,
        "bzb_jump_low": path,
        "bzb_small": {"prior": {*at, "BZbFixed"}},
        "bzb_above": {**path, "prior": {*at, "BZbFixed"}},
        "bzb_fixed": path,
        "bzb_uniform": path,
        "bzb_split": data,
        "bzb_outside": uniform,
        "bzb_least": {**data, "read": {"BOTotal"}, "miss": {"BEBox"}},
        "bzb_delete": {**data, "obs": part},
        "bzb_loss": {**data, "least": {*part, "BEBox", "BZbLeast"}, "obs": part, "bad": {"BEBox"}},
        "bzb_failure": uniform,
        "bzb_outer": {**data, "fac": {"BBFactors"}, "lost": part, "stride": {*part, "BKAt"}},
    }
    for name, wanted in expected.items():
        used = {}
        for binder, _, _, terms in records[NS+name]:
            hits = set()
            for term in terms:
                if term.startswith(NS):
                    hits.update(scopes[term[len(NS):]] & interest)
            if hits:
                require(binder not in used, "Duplicate named input in " + name)
                used[binder] = hits
        require(used == wanted, "Recheck named inputs in " + name + " " + str(used))
        yield name, {arg: sorted(tests) for arg, tests in used.items()}


def matched_inputs(records):
    """Keep the actual path, support and precision parameters in scope."""
    prior_matched_inputs(records)
    require(records[NS+"bzb_together"] == records[NS+"byy_rank"],
            "Different recorded inputs in bzb_together")
    print("Identical recorded inputs | byy_rank, bza_locked and bzb_together.")
    fixed = records[NS+"bzb_fixed"]
    uniform = records[NS+"bzb_uniform"]
    require([arg for arg in uniform if arg[0] not in {"t", "ht", "nt"}] == fixed,
            "The fixed-length and uniform proofs must use the same coefficient and path")
    require([arg for arg in records[NS+"bzb_failure"] if arg[0] not in {"m", "hm", "nm"}]
            == records[NS+"bzb_outside"], "Different rows or supports in the failure and outside tests")
    print("Matched inputs | bzb_uniform adds the positive base support t to bzb_fixed.")
    print("Matched inputs | bzb_failure adds the positive multiplier m to bzb_outside.")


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
             "BZaPair", "BZaFour", "BYzRoot"} <= scopes["bza_core"],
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
    restricted = {"BUIndependent", "BUFree", "BUAdvance", "BOFades", "BOThin", "BUClaim", "BUStep", "BUBSD"}
    supports = {"CountLength", "BFsInside", "BFsKeep", "BOTotal", "BEBox"}
    for name in ("BZbUniform", "BZbFailure", "BZbSome", "BZbEvery"):
        require(supports <= scopes[name] and not scopes[name] & restricted,
                "Recheck the support and bound in " + name)
    require({"BZbCore", "BZbSplit", "BZbStride", "BZbLate", "BZbFailure", "BZbUniform",
             "BUCoeff", "BUMask", "BORepeat"} <= scopes["bzb_direct"]
            and not scopes["bzb_direct"] & restricted,
            "Check the original row and failure criterion on the selected datum")
    require({"BYyHit", "BARead", "BUCoeff", "BORepeat"} <= scopes["bzb_cells"]
            and not scopes["bzb_cells"] & restricted, "Check the marked cells on this row")
    require({"BFsInside", "BFsKeep", "BARead", "BKAt", "BOTotal"} <= scopes["BZbMarks"]
            and not scopes["BZbMarks"] & (restricted | {"BYyHit"}), "Check the common marked prime and scale")
    require({"BUIndependent", "BVPick", "BYySub", "BZbMarks", "BZbLate", "BZbFailure", "BORepeat", "BUCoeff"}
            <= scopes["bzb_together"] and not scopes["bzb_together"] & {"BOFades", "BOThin", "BUClaim", "BUBSD"},
            "Check the rank criterion and the conditional failure clause")
    for name in ("bzb_base", "bzb_fixed", "bzb_uniform"):
        require({"BUMask", "BUCoeff", "BORepeat", "BZbAt", "BZbBand"} <= scopes[name]
                and not scopes[name] & restricted, "Unexpected restriction on the actual row in " + name)
    require({"BZbLeast", "BZbLoss", "BZbFailure", "BZbUniform"} <= scopes["bzb_failure"]
            and not scopes["bzb_failure"] & restricted, "Check minimality and the deletion sign")
    require({"BZbSome", "BZbEvery", "BZbUniform", "BOThin"} <= scopes["bzb_outside"]
            and not scopes["bzb_outside"] & (restricted - {"BOThin"}),
            "Check both comparison directions for the complementary total")
    require({"BBFactors", "BFsInside", "BFsKeep", "BOTotal", "BKAt"} <= scopes["bzb_outer"]
            and not scopes["bzb_outer"] & restricted, "Check the stride at primes with p² > n")
    require({"BBGrowth", "BBNegligible", "BCrSmall"} <= scopes["bzb_nonunit"] and
            not scopes["bzb_nonunit"] & restricted, "A rank or fading assumption in bzb_nonunit")
    require({"BLWeight", "BLRest", "BLIndex", "BOTotal", "Box"} <= scopes["BZbWindow"] and
            not scopes["BZbWindow"] & restricted, "Unexpected hypothesis in BZbWindow")
    require({"BZbWindow", "BBGrowth", "BBNegligible", "BCrSmall", "BUIndependent", "BOFades",
             "BVPick", "BYySub", "BInPass", "BORepeat", "BUCoeff"} <= scopes["BZbJoint"] and
            not scopes["BZbJoint"] & {"BUBSD", "BUClaim", "BUStep"}, "Changed scope of BZbJoint")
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
    print("Uniform support | bzb_uniform fixes the base, length cap and precision before the cutoff.")
    print("Split | bzb_split adds the signed inside and outside readings at the same endpoint.")
    print("Complement | bzb_outside assumes the inside bound. BZbSome may choose the support after n.")
    print("Minimum | bzb_least starts with a failing full total. Each smaller positive multiplier passes.")
    print("Deletion | bzb_failure uses one least multiplier of length above g and one sign across all its prime deletions.")
    print("Stride | bzb_outer identifies the deleted total when p² exceeds the endpoint and p divides the support.")
    print("Same prime | BZbMarks uses G at p in both the marked cell sum and the deletion product.")
    print("Rank | bzb_together puts the base support after each replacement pair. Its BZbLate clause constrains a failure if one occurs.")
    print("Nonunits | bzb_nonunit gives both weight bounds and the first-sum bound at every depth without independence.")
    print("Last weight | bzb_same identifies the surviving count with the final weight on the marked prime.")
    print("Replacements | bzb_no_common rules out a fixed finite exclusion across all second-list replacements.")
    print("Successor | bzb_jump uses a single proper-divisor reading for both differences at the same n ≥ 2.")
    print("Window | bzb_window still tests the middle difference on the simultaneous lower and upper bounds.")
    print("Open at depth zero | This proof leaves BOThin for the actual BUCoeff unresolved.")
    print("Open at every successor | BUStep asks for BOThin on BODiv G exactly when BUAdvance holds.")
    print("Open in the support tests | A cutoff for each fixed length cap gives no common cutoff over all lengths here.")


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
             "BYyHit", "BYyChecks", "BYzOne", "BYzAll", "BYzMarks", "BYzCore", "BYzJoint", *FOUR_RULES, *SUPPORT_RULES, "CountLength", "BKAt"}
    for name in ("BQtFace", "BYvCore", "BYvFace", "BYvJoint", "byv_span", "byv_extract", "byv_face",
                 "BYwCore", "BYwJoint", "byw_fixed", "byw_lift", "byw_tail", "byw_loss", "byw_support", "byw_all",
                 "byw_core", "BYwFace", "byw_face", "byw_extract", "byw_joint",
                 "byx_rank", "byx_uniform", "byx_tail", "BYxJoint", "byy_rank", "byy_together",
                 "byz_core", "byz_pick", "byz_uniform", "byz_tests", "byz_marks", "byz_meet", "BYzJoint",
                 *FOUR_STATEMENTS, "BZaJoint", *SUPPORT_STATEMENTS, *SUPPORT_RULES):
        print("Expanded statement", name, *sorted(scopes[name] & focus))
    # These earlier source clauses are pinned by check_predecessors.
    for test in (initial_tests(rows), advancement(scopes)):
        for record in test:
            print(*record)
    for left in ("BUIndependent", "BUFree", "BUAdvance", "BXqSupply", "BYuMeet", "BQtFace"):
        for right in ("BOThin", "BOFades", "BYzOne", "BYzAll", "BYzMarks", "BZaOne", "BZaAll", "BZaMarks",
                      "BZaEdge", "BOTotal", "BEAfter", "BYqBoth", "BYqPay", "BYwAll", "BYwCross",
                      "BZbUniform", "BZbFailure", "BZbSome", "BZbEvery"):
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
                 *FOUR_STATEMENTS, *SUPPORT_STATEMENTS, "bzb_direct", "bzb_return"):
        for target in ("BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BOThin", "BOFades", "BUBSD"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    require("byy_together" in original and "byy_rank" not in original, "Recheck the combined test")
    print("The BYy rank test uses G at the prime endpoint, independent of the growth verdict.")
    print("byy_together tests the conjunction on that same marked row. It leaves both implications open.")
    require({"BYzJoint", "byz_meet", "byz_joint"} <= original and
            {"byz_tests", "byz_core"}.isdisjoint(original), "Check the scope of the column statements")
    require({"BZaJoint", "bza_meet", "bza_locked", "bza_joint"} <= original and
            {"bza_edge", "bza_tests", "bza_core"}.isdisjoint(original),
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
        if name in selected or name in rules or location.startswith(("bsd-exchange/", "bsd-cross-difference/", "bsd-column-pairs/", "bsd-four-columns/", "bsd-moving-support/")):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
