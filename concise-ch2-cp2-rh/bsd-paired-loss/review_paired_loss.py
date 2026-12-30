"""Review the joint restrictions on a single row, family and depth.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import gzip
import json
import re

from check_paired_loss import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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
    """Pair every direct kernel reference in a type or definition with its source."""
    declarations = list(statements())
    for target in ("BUBSD", "BUClaim", "BUStep", "BUAdvance",
                   "BKQuestion", "BMoTest", "BRvTest", "BMvMeet", "BYlMarks", "BYlSmall",
                   "BRcJoint", "BYnPeak", "BYnMarked", "BYnForce", "BYnSide",
                   "BYoScan", "BYoTest", "BYoRun", "BYoFailure", "BYoCore", "BYoJoint",
                   "BYpHit", "BYpRead", "BYpQuiet", "BYpSpan", "BYpCutoff", "BYpAcross",
                   "BYpGrowth", "BYpJoint", "BYpEmpty", "BYqCore", "BYqPay", "BYqBoth", "BYqTail", "BYqJoint",
                   "BYrMarks", "BYrTriple", "BYrBack", "BYsCore", "BYsJoint", "BYrChange", "BYrIncrement",
                   "BYsCut", "BYsPair", "BYsEven", "BYsCross", "BYsNear", "BYsSmall", "BYsTogether", "BYsCommon",
                   "BYtCell", "BYtMark", "BYtPair", "BYtWeight", "BYtBound", "BYtTogether", "BYtGap", "BYtSmall", "BYtCore", "BYtJoint"):
        kernel = {name for name, row in rows.items()
                  if NS+target in row[3 if row[1] == "definition" else 4]}
        source = [(kind, name, location, " ".join(stmt.split()))
                  for kind, name, location, stmt in declarations
                  if name not in {target, "byo_direct", "byo_return", "byo_model", "byp_direct", "byp_return", "byp_model", "byq_direct", "byq_return", "byq_model",
                                  "byr_direct", "byr_return", "byr_model", "bys_direct", "bys_return", "bys_model"} and re.search(r"\b"+target+r"\b", stmt)]
        require(kernel == {NS+entry[1] for entry in source} and len(source) == len(kernel),
                "Unmatched kernel references to " + target)
        yield target, source


def joint_clauses(rows, groups):
    """Keep surrounding binders and implications for each candidate found by name."""
    focus = set().union(*groups.values())
    focus.update(("BXqTogether", "BXyJoint", "BWnResult", "BMagResult", "BCvResult", "byl_marks", "byl_limit", "byl_joint", "BYmPass", "BYmMarks", "BYmJoint",
                  "bym_limit", "bym_joint", "BYmGain", "BYnJoint", "BYnPeak", "BYnForce", "BYnMarked"))
    for kind, name, location, source in statements():
        if name not in focus:
            continue
        row = rows[NS+name]
        deps = row[3 if kind == "def" else 4]
        for target in ("BOFades", "BUIndependent", "BUAdvance", "BOThin", "BCrSmall", "BUBSD"):
            if re.search(r"\b"+target+r"\b", source):
                require(NS+target in deps, "Missing direct reference in " + name)
        yield name, location, source


def advancement(scopes):
    """Track which clauses still require fading inside each consequence."""
    first = frontier(scopes, "BUAdvance", "BOThin")
    tests = {
        "bcn_sample": ("BCnSample", "BOFades Q e o F i ↔ BGrMesh Q e o p"),
        "bcn_marks": ("BSlActive", "BOFades Q e o (BSlSlice Q e o d t G) j ↔ BOFades Q e o F k"),
        "bop_slice": ("BOpSlice", "IntrinsicSum Q i e l → BOFades Q e o F l →"),
        "bsp_span": ("BSpMarked", "¬ SameRow Q j o → BOFades Q e o G j →"),
    }
    require(first == {"BUStep", *tests}, "Reinspect advancement and thinness")
    restricted = bodies({name for name, _ in tests.values()})
    for name, (result, clause) in tests.items():
        require(result in scopes[name], "Missing restriction on " + name)
        require(clause in " ".join(restricted[result].split()), "Changed guard in " + result)
        yield name, result, clause


def initial_tests(rows):
    """Check both sides of the zero-depth references and the strict replacements."""
    initial = re.compile(r"BOThin Q e o \(BUCoeff [^()]*\)|BOFades Q e o \(BUCoeff [^()]*\) o\b"
                         r"|BOFades Q e o \w+ o\b|BMvMeet Q e o \w+ \w+ \w+ o\b")
    expected = {
        "BKQuestion": ("required in the question", ": Prop := BOThin Q e o (BUCoeff Q e o A B h) ∧"),
        "BUStep": ("required in the question", ": Prop := BOThin Q e o (BUCoeff Q e o A B h) ∧"),
        "BMoTest": ("required in the question", ": Prop := BOThin Q e o (BUCoeff Q e o A B h) ∧"),
        "BRvTest": ("required in the question", ": Prop := BOThin Q e o (BUCoeff Q e o A B h) ∧"),
        "BYqJoint": ("hypothesis", "BOFades Q e o (BUCoeff Q e o A B h) o → BYqPay"),
        "BMagResult": ("signed hypothesis, absolute failure",
                       "(¬ BOThin Q e o (BSmSize Q e o (BUCoeff Q e o A B h))) ∧ (BOThin Q e o (BUCoeff Q e o A B h) →"),
        "BMvResult": ("equivalent joint test", "BMvMeet Q e o A B h o t ↔ BOFades Q e o (BUCoeff Q e o A B h) o"),
        "bcr_zero": ("equivalent on a general row", "BOFades Q e o G o ↔ BOThin Q e o G"),
        "bcn_read": ("hypotheses on two passes",
                     "(here : BOFades Q e o G o ↔ BOFades Q e o F i) (next : BOFades Q e o G e)"),
    }
    seen = set()
    for kind, name, location, text in statements():
        stmt = " ".join(text.split())
        matches = list(initial.finditer(stmt))
        if not matches:
            continue
        require(name in expected and name not in seen, "Inspect initial test in " + name)
        seen.add(name)
        label, clause = expected[name]
        require(clause in stmt and len(matches) == (2 if name == "BMvResult" else 1),
                "Changed initial test in " + name)
        for match in matches:
            require(NS+match[0].split()[0] in rows[NS+name][3 if kind == "def" else 4],
                    "Missing kernel reference in " + name)
        yield name, location, label, clause
    require(seen == set(expected), "Lost an initial test")
    for name, clause in {
        "bmv_meet": "BMvMeet Q e o A B h i t ↔ BUIndependent Q e o A B i ∧ BOFades Q e o (BUCoeff Q e o A B h) i",
        "byk_trial": "BYkTrial Q e o A B C x G R (BOThin Q e o) ↔ BOAgree Q e o (BODiv Q e o G) R ∧ BOFades Q e o (BUCoeff Q e o A B h) j"
    }.items():
        text = bodies({name}, theorems=True)[name]
        require(clause in " ".join(text.split()) and NS+"BOFades" in rows[NS+name][4],
                "Recheck the conjunction in " + name)
        yield name, text.splitlines()[0], "joint requirement", clause


def restrictions(rows):
    """Keep premise direction and quantifier order visible at the same candidate."""
    clauses = {
        "BYoRun": ("BUFree Q e o A B C x → BPySteps Q e o A B h p j (BUSpan Q e o A B C x)",),
        "BYpJoint": ("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →",
                     "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BVOutside Q e o (fun p => BYpQuiet Q e o A B p i F G)",
                     "∀ s, BUIndependent Q e o A B s ↔ ∃ T, BZkChain Q e o (BYpSpan Q e o A B i F G) s T"),
        "BYpSpan": ("∀ n, rc_count Q e o n", "∃ a, rc_count Q e o a", "Within Q e o n a ∧ BVOutside"),
        "BYpQuiet": ("∃ b, rc_count Q e o b ∧ ∀ a N v k", "Within Q e o b a → BYpRead"),
        "BYqJoint": ("BOFades Q e o (BUCoeff Q e o A B h) o → BYqPay",),
        "BYsCore": ("BUFree Q e o A B C r ↔ ¬ C r ∧ ∀ x, BUSpan Q e o A B C r x → ¬ C x →",
                    "∃ t, BULine Q e o A B x x t ∧ ¬ C t ∧ ¬ BUSpan Q e o A B C t x"),
        "BYsTogether": ("BUFree Q e o A B C x →", "BYsCut Q e o A B C x t ∧",
                        "(∀ a c, G a c ↔ H a c ∧ I a c) ∧ BVOutside Q e o (BYsCommon Q e o A B h n l N G H I)"),
        "BYtBound": ("∃ b, rc_count Q e o b", "∀ n, rc_count Q e o n", "∀ W, BOData Q e o W → BYtWeight Q e o t d W",
                     "BLAt Q e o (BSmSize Q e o G) W n", "BEBox Q e o m n n z"),
        "BYtCore": ("BORepeat Q e o (BUCoeff Q e o A B h) i G → ∃ t", "BPgUnit Q e o t", "BSmSize Q e o G",
                    "BYtBound Q e o t d G", "∃ r, BYtPair Q e o A B t d r F x y z a b c"),
        "BYtPair": ("BPgPrime Q e o r p → BPgPrime Q e o t p", "∀ u v", "BYtMark Q e o A B r F x y z p u",
                    "BYtMark Q e o A B r F a b c p v", "¬ SameRow Q u v"),
        "BYtTogether": ("∃ b, rc_count Q e o b", "∀ n F x v", "BYtWeight Q e o t d F",
                        "BOTotal Q e o (BODiv Q e o G) n x", "BYjRest Q e o n F", "BEBox Q e o j n n z",
                        "am_mul Q e o n x y ∧ IntrinsicSum Q u v y"),
        "BYtGap": ("∃ b, rc_count Q e o b", "∀ n, rc_count Q e o n", "∀ F H v r",
                   "BYjRest Q e o n F", "BYjRest Q e o n H", "∃ i, IntrinsicSum Q v i r ∧ BEBox Q e o m n n i"),
        "BYtJoint": ("BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j → ∃ t",
                     "BYtTogether Q e o t d G ∧ BYtGap Q e o t d G", "BVPick Q e o A B i C F", "BUFree Q e o A B C x →",
                     "BYsCut Q e o A B C x a", "BYtPair Q e o A B t d r F x y z a b c",
                     "BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYtSmall Q e o G (BYtMark Q e o A B r F x y z)",
                     "BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYtSmall Q e o G (BYtMark Q e o A B r F a b c)"),
        "BUStep": ("BOThin Q e o (BUCoeff Q e o A B h) ∧", "∀ s G, BORepeat Q e o (BUCoeff Q e o A B h) s G →",
                   "BOThin Q e o (BODiv Q e o G) ↔ BUAdvance Q e o A B s"),
    }
    definitions = bodies(set(clauses))
    for name, ordered in clauses.items():
        stmt = " ".join(definitions[name].split())
        require(rows[NS+name][1] == "definition", "Expected definition " + name)
        cursor = 0
        for clause in ordered:
            start = stmt.find(clause, cursor)
            require(start >= cursor, "Recheck binding or premise in " + name)
            cursor = start + len(clause)
            yield name, clause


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
    output = " ".join(bodies({"BCuOutput"})["BCuOutput"].split())
    require("IntrinsicSum Q l e j → BOFades Q e o (BUCoeff Q e o A B h) j → ∀ r" in output,
            "Recheck the fading clause of the grid output")
    print("Initial tests and joint requirements")
    for record in initial_tests(rows):
        print(*record)
    print("Restrictions in source order")
    print("BCuOutput", output)
    for name, clause in restrictions(rows):
        print(name, clause)
    scopes = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    # Expand declaration types without using the proofs of the equivalences.
    # This detects precisely the common reading in the two *definitions*.
    both = scopes["BUIndependent"] & (scopes["BOFades"] | scopes["BUCoeff"])
    require(both == {"BUError"}, "Changed common RH definition of the two rank tests")
    print("Common RH definitions of BUIndependent and BOFades with BUCoeff", *sorted(both))
    shared = scopes["BYpSpan"] & scopes["BYpQuiet"]
    require({"BUError", "BYpHit", "BYpRead", "BVLeft", "BVInsert", "BMvRead", "BOTotal"} <= shared,
            "Different responses on the two sides")
    require(not {"BUPoint", "BUIndependent", "BUFree", "BVPick", "BOThin", "BOFades"} &
            (scopes["BYpSpan"] | scopes["BYpQuiet"]), "Rank or point assumption in response test")
    print("Definitions shared by the two grid observations", *sorted(shared))
    for name in ("BPyStep", "BPySteps", "BYoScan", "BYoTest", "BYoRun", "BYpSpan", "BYpQuiet"):
        print("Definitions shared with BUFree by", name, *sorted(scopes[name] & scopes["BUFree"]))
    tests = {
        "BYtCore": ({"BUCoeff", "BYtWeight", "BYtBound", "BYtPair", "BYtCell", "BPgUnit", "BSmSize"},
                    {"BOFades", "BOThin", "BUIndependent", "BUFree", "BYsCut"}),
        "BYtTogether": ({"BODiv", "BOTotal", "BYjRest", "BSmSize", "BLAt", "BYtWeight"},
                        {"BOFades", "BOThin", "BUIndependent", "BUFree"}),
        "BYtGap": ({"BLAt", "BYjRest", "BYtWeight", "BEBox"}, {"BOThin", "BOFades", "BUFree"}),
        "BYtJoint": ({"BYtTogether", "BYtGap", "BYtPair", "BYsCut", "BUFree", "BYtSmall", "BOFades", "BVPick"},
                     {"BUClaim", "BUBSD", "BUIndependent"}),
        "BVList": ({"BVFresh", "BUPoint"}, {"BUFree", "BUChain", "BOFades"}),
        "BVPick": ({"BUFree", "BUSpan", "BUPoint"}, {"BOFades", "BOThin"}),
        "bv_forget": ({"BVPick", "BVList", "BUChain"}, {"BOFades"}),
        "bk_room": ({"BKRoom", "BUFree", "BVList", "BUClosed"}, {"BOFades"}),
        "bsp_pick": ({"BVPick", "BUIndependent", "BSpMarked"}, {"BUBSD"}),
        "bsp_span": ({"BUAdvance", "BUFree", "BVList", "BSpMarked"}, {"BVPick"}),
        "bsp_list": ({"BVList", "BSpMarked", "BSpColumn"}, {"BUFree", "BVPick"}),
        "bsm_advance": ({"BUAdvance", "BGdPath", "BUCoeff", "BODiv"}, {"BOThin", "BOFades"}),
        "BBLayer": ({"BBGrowth", "BBMiddle", "BOFades", "BUIndependent"}, {"BUClaim"}),
        "bsr_match": ({"BSrMeasure", "BGeRead", "BUIndependent", "BOFades"}, {"BUClaim"}),
        "bu_step": ({"BUClaim", "BUStep", "BUAdvance", "BOThin"}, set()),
        "bmv_meet": ({"BUIndependent", "BOFades", "BMvMeet"}, {"BUClaim"}),
        "BMvPair": ({"BUFree", "BMvRead", "BARead", "BUCoeff"}, {"BUIndependent", "BOFades", "BOThin"}),
        "brc_corners": ({"BUChain", "BCuTrace", "BPySteps", "BUCoeff"}, {"BOFades", "BOThin"}),
        "BYpCore": ({"BYpGrowth", "BOTotal", "BUCoeff"}, {"BOFades", "BOThin", "BUChain"}),
        "BYsCore": ({"BYsCut", "BYsCross", "BYsNear", "BULine", "BUSpan", "BUFree", "BUPoint"},
                       {"BOFades", "BOThin", "BUCoeff", "BOTotal", "BYrBack", "BYrSide", "BYsPair", "BYsEven", "BUChain"}),
        "BYsCut": ({"BYsNear", "BYsCross", "BULine", "BUSpan"}, {"BUFree", "BUChain", "BUCoeff"}),
        "bys_marks": ({"BYrMarks", "BYrTriple", "BYsCut", "BUSpan"}, {"BUCoeff", "BOFades"}),
        "BYrIncrement": ({"BUCoeff", "BORepeat", "BLRest", "BOTotal"}, {"BUFree", "BUChain", "BOThin"}),
        "BYrChange": ({"BUCoeff", "BYrIncrement", "BCuBalance", "CountRead"}, {"BUFree", "BVPick", "BOFades"}),
        "BYsCommon": ({"BYrIncrement", "BCuBalance", "CountRead", "BUCoeff", "BOTotal"}, {"BUFree", "BUChain", "BOFades"}),
        "BYsTogether": ({"BYsCut", "BYrMarks", "BYsCommon", "BUFree", "BUCoeff"}, {"BUClaim", "BUBSD", "BOFades"}),
        "BYsJoint": ({"BYsCut", "BYrMarks", "BYrChange", "BYrIncrement", "BUFree", "BCuOutput"}, {"BUClaim", "BUBSD"}),
        "BYqCore": ({"BYqTail", "BYqBoth", "BUCoeff", "BClLoss", "BOTotal", "BSpRough"},
                       {"BOFades", "BOThin", "BUChain", "BYqMass", "BYqImage", "BYqPart"}),
        "BYqJoint": ({"BOFades", "BYqPay", "BUCoeff", "BSpRough"}, {"BUIndependent", "BUBSD"}),
        "BYqPay": ({"BClLoss", "BOTotal"}, {"BOFades", "BOThin", "BUIndependent", "BYqTail"}),
        "BYqMass": ({"BYqImage", "BYqPart", "BOScan", "BSmSize"}, {"BUIndependent", "BOFades"}),
        "BYpHit": ({"BMvRead", "BVInsert", "BVCell"}, {"BUFree", "BOFades", "BOThin"}),
        "BYpSpan": ({"BZkRead", "BYpRead", "BYpHit", "BVOutside"}, {"BUFree", "BOFades", "BOThin"}),
        "BYpQuiet": ({"BYpRead", "BYpHit", "BMvRead"}, {"BOFades", "BOThin", "BUFree"}),
        "BYpAcross": ({"BUPoint", "BYpRead", "BYpHit", "BZkRead"}, {"BUFree", "BOFades"}),
        "BYpCutoff": ({"BYpRead", "BYpHit", "BVOutside"}, {"BOThin", "BOFades", "BUFree"}),
        "BYpEmpty": ({"BOFades", "BUIndependent", "BYpSpan", "BYpQuiet", "BUCoeff"},
                     {"BUBSD", "BUClaim", "BVPick"}),
        "BYpJoint": ({"BYpGrowth", "BYpSpan", "BYpQuiet", "BYpCutoff", "BUFree", "BOFades", "BUIndependent"},
                     {"BUBSD", "BUClaim"}),
        "BYoScan": ({"BVCell", "BVLeft", "BOTotal"}, {"BUFree", "BOFades"}),
        "BYoTest": ({"BMvRead", "BVInsert", "BEBox"}, {"BOFades", "BUFree"}),
        "BYoFailure": ({"BKAt", "BYoScan", "BMvRead", "BEBox"}, {"BUFree", "BOFades", "BOThin"}),
        "BYoRun": ({"BPySteps", "BYoScan", "BUFree"}, {"BOFades", "BOThin"}),
        "BXqTogether": ({"BEAfter", "BUIndependent", "BXqSupply", "BOFades"}, {"BUClaim", "BUBSD"}),
        "BXyJoint": ({"BEAfter", "BUIndependent", "BWsRun", "BXyMarks"}, {"BOFades", "BUClaim"}),
        "BYoJoint": ({"BYoRun", "BYoFailure", "BUCoeff", "BOFades", "BWnSlope", "BYoTest"},
                      {"BUClaim", "BUBSD", "BUIndependent"}),
        "byn_read": ({"BMvRead", "BFsKeep", "BUCoeff", "BORepeat"}, {"BOFades", "BOThin"}),
        "BYnMarked": ({"BMvRead", "BPySteps", "BOTotal"}, {"BYmError", "BOFades", "BUIndependent"}),
        "byn_side": ({"BYnSide", "BOFades", "BYnForce"}, {"BUIndependent", "BUChain"}),
        "BYnJoint": ({"BUChain", "BOFades", "BYnMarked", "BCuTrace", "BYnForce"}, {"BUBSD", "BUClaim"}),
    }
    focus = set.union(*(need | ban for need, ban in tests.values()))
    for name, (need, ban) in tests.items():
        require(need <= scopes[name] and not ban & scopes[name], "Unexpected scope of " + name)
        print("Statement", name, *sorted(focus & scopes[name]))
    selected = {"BUClaim", "BUBSD", "BUStep", "BUIndependent", "BOFades", "BOThin",
                "BYoRun", "BYpJoint", "BYpQuiet", "BYpSpan", "BYqJoint", "bu_step", "bu_begin", "bmv_meet", "brc_corners", "BRcJoint", "bym_joint",
                "BMvPair", "bmv_pair_read", "bmv_exchange", "BYdJoint", "BVFresh", "BVList", "BVPick", "bv_forget",
                "bk_supply", "BKRoom", "bk_room", "BSpColumn", "bsp_pick", "bsp_list", "BYjStart", "BYjTwo", "byd_inside"}
    print("\nConditions on the four advancement theorems")
    for name, result, clause in advancement(scopes):
        print(name, result, clause)
        selected.update((name, result))
    print("\nKernel references in statements and definitions, with surrounding clauses")
    for target, matches in target_references(rows):
        if target == "BUBSD":
            for _, name, _, stmt in matches:
                print(name, "BUBSD followed by equivalence" if
                      stmt.count("BUBSD Q e o ↔") == stmt.count("BUBSD") else "Review this target occurrence")
        print(target, len(matches), *(name for _, name, _, _ in matches))
        for kind, name, location, stmt in matches:
            offset = stmt.index(target + " Q e o")
            print(location, kind, name, stmt[max(0, offset-86):offset+108])
            if target in {"BUBSD", "BUClaim", "BUStep", "BUAdvance", "BMvMeet"}:
                selected.add(name)
    for left in ("BUChain", "BUFree", "BUIndependent", "BPySteps", "BCuTrace",
                 "BUAdvance", "BYnMarked", "BYoScan", "BYoRun", "BYpSpan", "BYpAcross", "BYqBoth", "BYqPay", "BYqTail",
                 "BYrMarks", "BYrChange", "BYrTriple", "BYsCut", "BYsNear", "BYsCore", "BYtCell", "BYtPair", "BYtBound", "BYtTogether", "BYtGap"):
        for right in ("BOThin", "BOFades", "BOTotal", "BYnForce", "BEAfter", "BYoTest", "BWnSlope", "BYpQuiet", "BYpCutoff"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
            if right in ("BOThin", "BOFades"):
                selected.update(joint)
    for name, suppliers in sorted(DIRECT.items()):
        for helper in suppliers:
            require(qualified(helper) in rows[NS+name][3], "Missing proof dependency " + helper)
            print(name, "uses", helper)
    for name in ("byt_direct", "byt_fold", "byt_pair", "byt_separate", "byt_joint", "byt_gap", "byt_small", "byt_together", "bys_action", "bys_drop", "bys_split", "bys_marks", "byr_change", "bys_joint", "bys_common", "bys_together", "byt_return"):
        for target in ("BUIndependent", "BUAdvance", "BUChain", "BUCoeff", "BOThin", "BOFades", "BUBSD",
                       "byr_product", "byr_triple", "byr_separate", "byr_increment", "BYrChange", "BCuOutput"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    print("\nKernel theorem binders and result constants, before expanding their definitions")
    # A symbol in a binder is different from a conclusion. Print the original
    # statement too, as an implication or disjunction may be inside that result.
    active = {"BUBSD", "BUClaim", "BUStep", "BUIndependent", "BUAdvance", "BOFades", "BOThin",
              "BYrMarks", "BYrTriple", "BYrIncrement", "BYrBack", "BYrChange", "BYsCore", "BYsJoint", "BYsCut",
              "BYtCell", "BYtMark", "BYtBound", "BYtSmall", "BYtPair", "BYtTogether", "BYtGap", "BYtCore", "BYtJoint"}
    recorded = json.loads(gzip.decompress((SAVED / "kernel.json.gz").read_bytes()))[1]
    for name, binders, result in recorded:
        if not name.startswith(NS):
            continue
        mentioned = {x.removeprefix(NS) for x in result} & active
        if not (name.startswith((NS+"bys_", NS+"byt_")) or mentioned & {"BUBSD", "BUClaim", "BUStep"} or
                (mentioned & {"BUIndependent", "BUAdvance"} and mentioned & {"BOFades", "BOThin"})):
            continue
        selected.add(name[len(NS):])
        assumptions = [(arg, c.removeprefix(NS)) for arg, _, _, deps in binders for c in deps
                       if c.removeprefix(NS) in active]
        print(name[len(NS):], "in binders", assumptions, "in result", sorted(mentioned))
    print("\nCandidate statements including their conditions")
    for name, _, _ in joint_clauses(rows, groups):
        selected.add(name)
    for kind, name, location, source in statements():
        if name in selected or location.startswith(("bsd-paired-loss/", "bsd-tangent-drop/", "bsd-chord-return/")):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
