"""Review restrictions in actual statement bodies, apart from proof use."""
import json
import re

from check_proper_return import CORE_ENTRY, ENTRY, NS, ROOT, SAVED, points, require, sha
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


def frontier(scopes, left, right):
    both = {n for n, s in scopes.items() if {left, right} <= s}
    return {n for n in both if not (scopes[n] - {n}) & both}


def inspect():
    rows = index(SAVED)
    anchor = points.lock.closure(rows, points.lock.ANCHOR)
    core = points.lock.closure(rows, CORE_ENTRY)
    aggregate = points.lock.closure(rows, ENTRY)
    require(anchor < core < aggregate, "Unexpected dependencies of the direct proof")
    for label, deps in (("Original datum", anchor), ("Direct theorem", core),
                        ("Direct beyond datum", core-anchor), ("With previous results", aggregate)):
        print(label, len(deps), "declarations,", sum(rows[n][1] == "theorem" for n in deps), "theorems")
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
                         "BHwCut", "BHwLoss", "bhw_rigid", "BBProjection", "BIvJoint", "BUPoint", "bu_detect"}
    selected.update(n for n in scopes if re.match(r"^(BVu[A-Z]|bvu_)", n))
    for pair, front in meetings(scopes):
        print(*pair, "innermost occurrences", len(front), *sorted(front))
        selected.update(front)
    for left in ("BUFree", "BCdRest", "BPgRest", "BExRecur", "BTSpin", "BKrBand", "BWnRoot", "BVuJump", "BVuBack", "BInStack", "BSzStop", "BVuExcess"):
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
    print("\nRecovery of independence from a run")
    path = ("bwy_split", "bwy_run", "bws_chain", "bpy_rank", "bpy_chain", "bsg_meet")
    for outer, inner in zip(path, path[1:]):
        require(NS + inner in rows[NS + outer][3], "Missing proof step at " + outer)
        print(outer, "uses", inner)
    print("\nFirst direction and the change in a full column")
    for path in (("bvu_return", "bkr_identity", "bkr_ordered", "bkr_separate", "bkr_agree"),
                 ("bkr_rank", "bkr_take", "bhw_first"),
                 ("bkr_rank", "bkr_gap", "bkr_loss", "bkr_loss_growth", "bhw_many"),
                 ("bkr_mixed", "bkr_escape", "bkr_sign", "bkr_rank"),
                 ("bkr_mixed", "bkr_often", "bex_descend"),
                 ("bkr_bounds", "bkr_bound", "bkr_pack", "bkr_map", "bkr_at_power", "bkr_advance", "bkr_edge")):
        for outer, inner in zip(path, path[1:]):
            require(NS + inner in rows[NS + outer][3], "Missing proof step at " + outer)
            print(outer, "uses", inner)
    print("\nOne terminal observation, stopped paths and signed differences")
    for path in (("bvu_direct", "bvu_core", "bvu_growth", "bvu_excess", "bvu_negative", "bdv_negative", "bex_follow"),
                 ("bvu_growth", "bvu_layers", "bvu_sub", "bvu_split", "bvu_zero"),
                 ("bvu_growth", "bvu_read", "bvu_cross", "bdv_signed", "bcr_cross"),
                 ("bvu_excess", "bvu_weight", "bsz_scan_zero"),
                 ("bvu_core", "bvu_jump", "bvu_slope", "bvu_last", "bvu_keep"),
                 ("bvu_jump", "bvu_insert", "bin_insert"),
                 ("bvu_return", "bvu_joint", "bvu_list", "bsz_grid", "bsz_square"),
                 ("bvu_joint", "bvu_single", "bpt_single")):
        for outer, inner in zip(path, path[1:]):
            require(NS + inner in rows[NS + outer][3], "Missing proof step at " + outer)
            print(outer, "uses", inner)
    print("\nStatement dependencies and proof dependencies")
    terms = {"BSgMeet", "BPySteps", "BWsRun", "BAUnbounded", "BUClaim", "BUIndependent", "BOThin", "BOFades", "BUBSD", "BUChain", "BUFree",
             "BORepeat", "BUCoeff", "BUCount", "BULine", "BUSpan", "BLjPair",
             "BSpSame", "BSpRed", "BUPoint", "BPoAt", "BUMask", "BOTotal", "BNpOnly", "BSpRough", "BWnRoot", "BCdRest", "BKrBand", "BExRecur", "BPgRest", "BVuTest", "BVuRows", "BVuBack", "BVuJump", "BVuRuns", "BVuExcess", "BInPass", "BInStack", "BSzGrid", "BSzStop", "BHwCut", "BHwLoss", "BPgUnit", "CountPrime", "CountDvd"}
    for name in sorted(n for n in scopes if re.match(r"^(BVu[A-Z]|bvu_)", n)):
        print(name, "type", *sorted(terms & scopes[name]))
        deps = points.lock.closure(rows, NS + name)
        print(name, "proof closure", *sorted(t for t in terms if NS+t in deps))

    print("\nAll direct dependencies beyond polar_select, including the direct theorem")
    for name in sorted(core-anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
