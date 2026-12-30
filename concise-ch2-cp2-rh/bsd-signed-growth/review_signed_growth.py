"""Review restrictions in actual statement bodies, apart from proof use."""
import json
import re

from check_signed_growth import CORE_ENTRY, ENTRY, NS, ROOT, SAVED, points, require, sha
from review_column_rank import index, measurements, meetings

def bodies(names, theorems=False):
    """Definition types omit the conjunctions. Read the hash-checked sources."""
    sources = json.loads((SAVED / "summary.json").read_text())["sources"]
    found = {}
    pattern = re.compile(r"^def (\w+) .*?(?=\n\S|\Z)", re.M | re.S)
    if theorems:
        pattern = re.compile(r"^theorem (\w+)\b.*?(?= :=)", re.M | re.S)
    for filename, digest in sources.items():
        if not filename.startswith("bsd-"):
            continue
        raw = (ROOT / filename).read_bytes()
        require(sha(raw) == digest, "Changed definition source " + filename)
        text = raw.decode()
        for match in pattern.finditer(text):
            name = match[1]
            if name not in names:
                continue
            require(name not in found, "Ambiguous definition " + name)
            line = text.count("\n", 0, match.start()) + 1
            found[name] = f"{filename}#L{line}\n{match[0].strip()}"
    require(found.keys() == names, "Missing definition " + str(names - found.keys()))
    return found


def zero_mentions():
    """Literal instances in definitions or signatures, excluding proof bodies.
    This is a source index, not a non-derivability test.
    """
    files = json.loads((SAVED / "summary.json").read_text())["sources"]
    targets = ("BOThin Q e o (BUCoeff Q e o A B h)",
               "BOFades Q e o (BUCoeff Q e o A B h) o")
    found = set()
    for filename, digest in files.items():
        if not filename.startswith("bsd-"):
            continue
        raw = (ROOT / filename).read_bytes()
        require(sha(raw) == digest, "Changed source " + filename)
        for match in re.finditer(r"^(def|theorem) (\w+).*?(?=\n\S|\Z)", raw.decode(), re.M | re.S):
            statement = match[0] if match[1] == "def" else match[0].split(" :=", 1)[0]
            if any(target in " ".join(statement.split()) for target in targets):
                found.add(match[2])
    return found


def frontier(scopes, left, right):
    both = {n for n, s in scopes.items() if {left, right} <= s}
    return {n for n in both if not (scopes[n] - {n}) & both}


def common(rows):
    """Maximal common definitions of the two actual tests on a fixed equation."""
    def deps(name):
        return points.lock.closure(rows, NS + name)
    left = deps("BUIndependent")
    # BOFades is generic. Apply the coefficient that occurs in BUClaim.
    right = deps("BOFades") | deps("BUCoeff")
    shared = left & right
    roots = shared - {d for n in shared for d in rows[n][3] if d != n}
    require(roots == {NS + "BUError", NS.removesuffix("RH.") + "rc_count"},
            "Changed common definitions of the two tests")
    return left, right, roots


def inspect():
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
    selected = direct | claims | {"BUBSD", "BUClaim", "BUIndependent", "BUAdvance", "BUFree", "BOThin",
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
    zero = zero_mentions()
    print("Literal depth-zero mentions on the original coefficient", len(zero), *sorted(zero))
    selected.update(zero | {"BXqSpan", "BXqSupply", "BXqGrid", "BXqLink", "BXqSpike", "BXqBudget", "BXqTogether", "bxq_rank", "BAInterval", "BAUnbounded", "BWsHit", "BMcCover", "BWsTogether", "BWsRun", "bws_tail", "bwy_run", "bwy_transfer_mass", "BXwOne", "BXwRead", "BXwRoom", "bxw_rank", "bxw_drop", "bxw_free", "bxw_base", "BLjPair", "BLjClear", "BEAfter", "BEBox", "bo_replace", "BUSpan", "BUClosed", "BUCoeff"})
    selected.update(n for n in scopes if re.match(r"^(BY[ab][A-Z]|by[ab]_)", n))
    for pair, front in meetings(scopes):
        print(*pair, "innermost occurrences", len(front), *sorted(front))
        selected.update(front)
    for left in ("BYbCore", "BYbJoint", "BYbSmall", "BYbMeet", "BYaCore", "BYaJoint", "BYaExample", "BUlBand", "BXzTest", "BXzScale", "BXzAgreement", "BXzPrefix", "BXyLevel", "BXqSpike", "BEAfter", "BWsRun", "BAUnbounded", "BUFree", "BXwOne", "BXwGrid", "BXwRead", "BSrBlocks", "BHwLoss", "BCdRest", "BPgRest", "BExRecur", "BTSpin", "BKrBand", "BWnRoot", "BVuJump", "BVuBack", "BInStack", "BSzStop", "BVuExcess"):
        for right in ("BOTotal", "BOFades", "BUChain", "BUIndependent", "BUCount"):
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
    print("\nFrom the input to the fixed scans and the existing tests")
    for path in (("byb_return", "byb_direct", "byb_core", "byb_alternative", "byb_sign",
                  "byb_sign_jump", "bcl_witness"),
                 ("byb_sign_jump", "byb_sign_slope", "byb_sign_window", "byb_sign_range"),
                 ("byb_alternative", "byb_choose", "bxy_period"),
                 ("byb_alternative", "byb_mass", "bq_box_mul"),
                 ("byb_alternative", "byb_double", "byb_period", "byb_fresh", "byb_align",
                  "byb_align_stride", "bsl_endpoint"),
                 ("byb_align", "bfs_column"),
                 ("byb_align", "be_total"),
                 ("byb_period", "byb_ratio_step", "byb_ratio_prime"),
                 ("byb_double", "byb_force", "byb_round"),
                 ("byb_alternative", "byb_floor", "row_count_descent"),
                 ("byb_alternative", "byb_spike", "byb_grow", "byb_past"),
                 ("byb_core", "byb_bound", "be_read"),
                 ("byb_return", "byb_joint", "bpy_steps"),
                 ("byb_joint", "bxq_link"),
                 ("byb_joint", "byb_meet", "byb_alternative"),
                 ("byb_meet", "bxy_level"),
                 ("byb_return", "bya_core", "bya_run", "bya_mass"),
                 ("byb_return", "bxz_example", "bxz_delay")):
        for outer, inner in zip(path, path[1:]):
            require(NS + inner in rows[NS + outer][3], "Missing proof step at " + outer)
            print(outer, "uses", inner)
    print("\nStatement dependencies and proof dependencies")
    terms = {"BYbCore", "BYbJoint", "BYbSmall", "BYbMeet", "BYbFloor", "BYbRate", "BYbRatio", "BYbDouble", "BSmSize", "BMcJoint", "BYaCore", "BYaJoint", "BYaExample", "BUlBand", "BXzScale", "BXzTest", "BXzAgreement", "BXzPrefix", "BXzCore", "BXzExample", "BUError", "BXyLevel", "BXyCore", "BXyMarks", "BXyJoint", "BWsHit", "BMcCover", "BWsTogether", "BXqSupply", "BXqSpan", "BXqTogether", "BXqGrid", "BXqLink", "BXqWitness", "BXqSpike", "BXqBudget", "BXqFirst", "BEAfter", "BXwOne", "BXwRead", "BXwGrid", "BXwGain", "BXwRoom", "BPoOrder", "BSrBlocks", "BCeGate", "BCeFit", "BSgMeet", "BPySteps", "BWsRun", "BAUnbounded", "BUClaim", "BUIndependent", "BOThin", "BOFades", "BUBSD", "BUChain", "BUFree",
             "BORepeat", "BUCoeff", "BUCount", "BULine", "BUSpan", "BLjPair",
             "BSpSame", "BSpRed", "BUPoint", "BPoAt", "BUMask", "BOTotal", "BNpOnly", "BSpRough", "BWnRoot", "BCdRest", "BKrBand", "BExRecur", "BPgRest", "BVuTest", "BVuRows", "BVuBack", "BVuJump", "BVuRuns", "BVuExcess", "BInPass", "BInStack", "BSzGrid", "BSzStop", "BHwCut", "BHwLoss", "BPgUnit", "CountPrime", "CountDvd"}
    for name in sorted(n for n in scopes if re.match(r"^(BYb[A-Z]|byb_)", n)):
        print(name, "type", *sorted(terms & scopes[name]))
        deps = points.lock.closure(rows, NS + name)
        print(name, "proof closure", *sorted(t for t in terms if NS+t in deps))

    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core-anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
