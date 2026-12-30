"""Locate joint constraints and check the common row, depth, endpoint and multiplicity.

The kernel graph distinguishes statement dependencies from proof use. Source
matches below are literal and may miss a renaming, an alias or a composition.
They provide a reading list, never a test of mathematical non-derivability.
"""
import json
import re

from check_doubling_tail import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
from review_grid_prefix import common, frontier, index, measurements, meetings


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


def check_alternative(statement):
    """Pin the same actual row, cutoff and precision across both outcomes."""
    expected = """theorem byc_alternative (w : rw_marked Q e o f M D P)
        (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
        (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
        (hm : rc_count Q e o m)
        (hk : rc_count Q e o k) (hb : rc_count Q e o b) :
        BYbSmall Q e o G m b ∨ BXqSpike Q e o G k b"""
    if "#L" in statement.split("\n", 1)[0]:
        statement = statement.partition("\n")[2]
    require(statement.split() == expected.split(), "Changed hypotheses or row in byc_alternative")


def check_rank(statement):
    """In particular, there is no BOFades assumption at any depth."""
    expected = """theorem byd_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
        (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) :
        (∃ C, BZkChain Q e o (BYdSpan Q e o A B i G s) j C) ↔ BUIndependent Q e o A B j"""
    if "#L" in statement.split("\n", 1)[0]:
        statement = statement.partition("\n")[2]
    require(statement.split() == expected.split(), "Changed hypotheses, length or row in byd_rank")


def check_prefix_rank(statement):
    """No marks, outcome, depth witness or projected point may be supplied."""
    expected = """theorem bye_rank (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) :
    (∃ C, BZkChain Q e o (BYeSpan Q e o f K L A B h) i C) ↔ BUIndependent Q e o A B i"""
    if "#L" in statement.split("\n", 1)[0]:
        statement = statement.partition("\n")[2]
    require(statement.split() == expected.split(), "Changed unmarked test or rank hypotheses")


def dependency_path(rows, start, target):
    """Give one shortest path through actual proof dependencies, if any."""
    from collections import deque
    queue = deque([[NS+start]])
    visited = set()
    while queue:
        path = queue.popleft()
        node = path[-1]
        if node in visited:
            continue
        if node == NS+target:
            return [n.removeprefix(NS) for n in path]
        visited.add(node)
        queue.extend(path+[n] for n in rows[node][3])
    return []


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


def check_propagation(statement):
    """The sign is chosen before selecting the positive gap or the later row."""
    expected = """theorem byf_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b) :
    ∃ z, (SameRow Q z m ∨ IntrinsicSum Q z m o) ∧
      ∀ j H, Smaller Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
      BYfRise Q e o H z (BYbSmall Q e o G m b)"""
    if "#L" in statement.split("\n", 1)[0]:
        statement = statement.partition("\n")[2]
    require(statement.split() == expected.split(), "Changed sign, rows or hypotheses in byf_all")


def inspect():
    check_propagation(bodies({"byf_all"}, True)["byf_all"])
    rows = index(SAVED)
    anchor = points.lock.closure(rows, points.lock.ANCHOR)
    core = points.lock.closure(rows, CORE_ENTRY)
    aggregate = points.lock.closure(rows, ENTRY)
    require(anchor < core < aggregate, "Unexpected dependencies of the direct proof")
    for label, deps in (("Original datum", anchor), ("Direct theorem", core),
                        ("Direct beyond datum", core-anchor), ("With previous results", aggregate)):
        print(label, len(deps), "declarations,", sum(rows[n][1] == "theorem" for n in deps), "theorems")
    left, right, roots = common(rows)
    for label, names in (("Maximal shared dependencies", roots), ("Independent only", left-right),
                         ("Fading of the actual coefficient only", right-left)):
        print(label, len(names), *sorted(n.split(".")[-1] for n in names))
    scopes = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    direct = {n for n in scopes if NS+"BUBSD" in rows[NS+n][
        3 if rows[NS+n][1] == "definition" else 4]}
    print("Direct mentions of BUBSD in statements and definitions", len(direct), *sorted(direct))
    claims = {n for n in scopes if NS+"BUClaim" in rows[NS+n][
        3 if rows[NS+n][1] == "definition" else 4]}
    print("Direct mentions of BUClaim in statements and definitions", len(claims), *sorted(claims))
    selected = direct | claims | {"bsr_single", "bcu_loss_count", "BClPair", "BSrGrid", "BCuList", "BVPick",
                         "BCnSample", "BGrLinear", "BGrMesh", "bgr_linear", "bcn_sample",
                         "BMvRead", "BKAt", "BARead", "BZkStep", "BZkChain", "BPyStep", "BEEq", "bmv_cells", "bce_hit", "bzk_step", "bzk_lift", "bzk_restore",
                         "BUBSD", "BUClaim", "BUIndependent", "BUAdvance", "BUFree", "BOThin",
                         "BOFades", "BUChain", "BULine", "BZkRead", "BZkMark", "bzk_rank",
                         "BMvMeet", "bmv_meet", "BMvResult", "BMagResult", "BKQuestion", "BRvTest", "BMoTest",
                         "BUReading", "bu_fixed", "bu_step", "BUStep", "bo_recover", "bws_tail", "biv_joint",
                         "BSpSame", "BSpRed", "BLoChain", "bsp_same", "bcl_both", "bfr_grid",
                         "bfr_fraction", "BPySteps", "bpy_chain", "BCnMark", "BSlFork", "BSlActive",
                         "BCnSample", "BOpSlice", "BSpMarked", "BWsRun", "BWsTogether", "BAUnbounded",
                         "bws_rank", "bws_chain", "bnp_support", "bpy_steps", "blj_chain", "bws_together",
                         "BSgMeet", "BSgFresh", "bsg_meet", "bpy_rank", "BACharge", "BUReading", "bwy_run", "bwy_split", "bwy_claim",
                         "BHwCut", "BHwLoss", "bhw_rigid", "BBProjection", "BIvJoint", "BUPoint", "bu_detect",
                         "BVuBack", "BVuTest", "BVuRows", "BVuJoint", "BVuJump", "BVuExcess", "BVuRuns",
                         "BCeFit", "BCeGate", "BCeTotal", "BHwMax", "BPoOrder", "BSrBlocks", "BSrClass", "BUInterval", "bce_hit"}
    print("Literal source matches in declarations, with no expansion of definitions")
    print("Check binders and hypotheses in the signatures below. Reused names can denote different witnesses.")
    for description, matches in same_row_mentions().items():
        print(description, len(matches), *sorted(matches))
        # Earlier wrappers can still be present in a hashed source file.
        selected.update(matches & scopes.keys())
        if matches - scopes.keys():
            print("Outside the current proof closure", *sorted(matches - scopes.keys()))
    selected.update({"BXqSpan", "BXqSupply", "BXqGrid", "BXqLink", "BXqSpike", "BXqBudget", "BXqTogether", "bxq_rank", "BAInterval", "BAUnbounded", "BWsHit", "BMcCover", "BWsTogether", "BWsRun", "bws_tail", "bwy_run", "bwy_transfer_mass", "BXwOne", "BXwRead", "BXwRoom", "bxw_rank", "bxw_drop", "bxw_free", "bxw_base", "BLjPair", "BLjClear", "BEAfter", "BEBox", "bo_replace", "BUSpan", "BUClosed", "BUCoeff"})
    selected.update(n for n in scopes if re.match(r"^(BY[abcdef][A-Z]|by[abcdef]_)", n))
    for pair, front in meetings(scopes):
        print(*pair, "innermost occurrences", len(front), *sorted(front))
        selected.update(front)
    for left in ("BYfPair", "BYfRise", "BYfFar", "BYfCore", "BYeCore", "BYeGrid", "BYeSpan", "BYeJoint", "BYeCompare", "BYeRise", "BYdRecover", "BYdFlat", "BYdCore", "BYdAll", "BYdSpan", "BYdChange", "BYdSmall", "BYdHit", "BYdAt", "BYcCore", "BYcRate", "BYbCore", "BYbJoint", "BYbSmall", "BYbMeet", "BYaCore", "BYaJoint", "BYaExample", "BUlBand", "BXzTest", "BXzScale", "BXzAgreement", "BXzPrefix", "BXyLevel", "BXqSpike", "BEAfter", "BWsRun", "BAUnbounded", "BUFree", "BXwOne", "BXwGrid", "BXwRead", "BSrBlocks", "BHwLoss", "BCdRest", "BPgRest", "BExRecur", "BTSpin", "BKrBand", "BWnRoot", "BVuJump", "BVuBack", "BInStack", "BSzStop", "BVuExcess"):
        for right in ("BOTotal", "BOThin", "BOFades", "BUAdvance", "BUChain", "BUIndependent", "BUCount"):
            front = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(front), *sorted(front))
            selected.update(front)
    # Record generated match helpers under their source theorems.
    generated = {n for n in selected if re.fullmatch(r"\w+\.match_\d+", n)}
    for helper in sorted(generated):
        owner = helper.split(".", 1)[0]
        require(NS+helper in points.lock.closure(rows, NS+owner), "Unattached matcher " + helper)
        print("Generated definition", helper, "in", owner)
        selected.add(owner)
    selected.difference_update(generated)
    definitions = {n for n in selected if rows[NS+n][1] == "definition"}
    for group, theorem in ((definitions, False), (selected-definitions, True)):
        for name, source in sorted(bodies(group, theorems=theorem).items()):
            print("\n", name, source)
    print("\nWhere marks enter earlier helper proofs")
    for start in ("BYfCore", "byf_push", "byf_all", "byf_small", "byf_pair", "byf_direct", "bye_span", "bye_rank"):
        for target in ("BVInsert", "BVLeft", "BMvRead", "BVPick"):
            path = dependency_path(rows, start, target)
            print(start, target, " -> ".join(path) if path else "absent")
    print("\nDirect use of the existing proof steps")
    for outer, suppliers in sorted(DIRECT.items()):
        for inner in suppliers:
            require(qualified(inner) in rows[NS + outer][3], "Missing proof step at " + outer)
            print(outer, "uses", inner)
    print("\nStatement dependencies and proof dependencies")
    terms = {"BUAdvance", "BODiv", "BOScan", "BSpSlice", "BYbCore", "BYbJoint", "BYbSmall", "BYbMeet", "BYbFloor", "BYbRate", "BYbRatio", "BYbDouble", "BSmSize", "BMcJoint", "BYaCore", "BYaJoint", "BYaExample", "BUlBand", "BXzScale", "BXzTest", "BXzAgreement", "BXzPrefix", "BXzCore", "BXzExample", "BUError", "BXyLevel", "BXyCore", "BXyMarks", "BXyJoint", "BWsHit", "BMcCover", "BWsTogether", "BXqSupply", "BXqSpan", "BXqTogether", "BXqGrid", "BXqLink", "BXqWitness", "BXqSpike", "BXqBudget", "BXqFirst", "BEAfter", "BXwOne", "BXwRead", "BXwGrid", "BXwGain", "BXwRoom", "BPoOrder", "BSrBlocks", "BCeGate", "BCeFit", "BSgMeet", "BPySteps", "BWsRun", "BAUnbounded", "BUClaim", "BUIndependent", "BOThin", "BOFades", "BUBSD", "BUChain", "BUFree",
             "BORepeat", "BUCoeff", "BUCount", "BULine", "BUSpan", "BLjPair",
             "BSpSame", "BSpRed", "BUPoint", "BPoAt", "BUMask", "BOTotal", "BNpOnly", "BSpRough", "BWnRoot", "BCdRest", "BKrBand", "BExRecur", "BPgRest", "BVuTest", "BVuRows", "BVuBack", "BVuJump", "BVuRuns", "BVuExcess", "BInPass", "BInStack", "BSzGrid", "BSzStop", "BHwCut", "BHwLoss", "BPgUnit", "CountPrime", "CountDvd"}
    terms.update(n for n in scopes if n.startswith(("BYc", "BYd", "BYe", "BYf")))
    terms.update({"CountRead", "BBHit", "BVCell", "BGdJump", "BViRead", "RRReads", "BKAt", "BMvRead", "BARead", "BZkChain", "BZkRead", "BZkStep", "BVLeft", "BVInsert"})
    for name in sorted(n for n in scopes if re.match(r"^(BYf[A-Z]|byf_)", n)):
        print(name, "type", *sorted(terms & scopes[name]))
        deps = points.lock.closure(rows, NS + name)
        print(name, "proof closure", *sorted(t for t in terms if NS+t in deps))

    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core-anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
