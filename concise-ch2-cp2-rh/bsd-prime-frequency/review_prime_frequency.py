"""Inspect the signed totals and all joint statements in the verified closure."""
from check_prime_frequency import NS, ROOT, SAVED, points, ROUTES, require, sha
from review_long import index, review, direct_targets, first_meetings, path, measurements
import json
import re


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


def meetings(scopes):
    """First statements reaching both tests, regardless of implication direction."""
    for pair in (("BUIndependent", "BOFades"), ("BUIndependent", "BOThin"),
                 ("BUAdvance", "BOThin")):
        both = {n for n, s in scopes.items() if set(pair) <= s}
        yield pair, {n for n in both if not (scopes[n] - {n}) & both}


def inspect():
    review(SAVED)
    rows = index(SAVED)
    first_meetings(rows)
    direct_targets(rows)
    scopes = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    selected = {"BUBSD", "BUClaim", "BUFree", "BUIndependent", "BUStep", "BUAdvance",
                "BUChain", "BOFades", "BOThin", "BGeRate", "BGeRead", "BFsInside",
                "BSrWalk", "BSrClass", "BSrBlocks", "BSrLevel", "BSrPoles", "BSrGrid",
                "BSrMeasure", "BSrResult", "BSpGap", "BSpMix", "BSpSlice", "BSpSmall",
                "BPzFixed", "BPzAt", "BPzWeight", "BPzSmall", "BPzBound", "BPzLoss",
                "BPzMark", "BPzResult", "BSlFork", "BCnMark", "BVPick", "BSpColumn", "BClLoss",
                "BMcReady", "BMcColumn", "BMcAt", "BMcCmp", "BMcCover", "BMcStage",
                "BMcPeaks", "BMcJoint", "BMcCancel", "BMcMark", "BMcResult"}
    direct = {n[len(NS):] for n, row in rows.items() if n.startswith(NS)
              and row[1] == "definition" and NS + "BUBSD" in row[3]}
    print("Direct appearances of BUBSD in definitions", len(direct), *sorted(direct))
    selected.update(direct)
    selected.update({"BXdResult", "BXdAll", "BXdSome", "BXdHit", "BXdDense", "BXdPrice",
                     "BXdSlot", "BXdDiv", "BXdMix", "BSpCut", "BDsPass"})
    selected.update({"BZkRead", "BZkOn", "BZkBox", "BZkStep", "BZkChain", "BZkMark",
                     "BZkNow", "BZkTail", "BZkResult", "BSqAt", "BSqFace", "BCeFit",
                     "BUClosed", "BUSpan", "BULine", "BUOn", "BUPoint", "BARead"})
    selected.update({"BHwLoss", "BHwFits", "BHwMax", "BHwGap", "BHwCut", "BHwHigh", "BHwPeaks", "BHwResult", "BCeGate", "BCeTotal", "BPgUnit", "BBFactors"})
    selected.update({"BEnMatch", "BEnCompare", "BEnRead", "BEnSquare", "BEnAt",
                  "BEnAdjacent", "BEnRelative", "BEnSmall", "BEnAtDepth", "BEnResult"})
    selected.update({"BRcProduct", "BRcWindow", "BRcFour", "BRcJoint", "BRcPick", "BRcSome", "BRcGap", "BRcResult", "BPySteps", "BCuCorners"})
    selected.update({"BUReading", "BUMask", "BUCoeff", "BOAgree", "BSgFresh", "BSgMeet", "BRcResult"})
    selected.update({"BPfRate", "BPfTimes", "BPfCell", "BPfTerm", "BPfResult", "BPfFew"})
    first = set()
    for pair, front in meetings(scopes):
        print(*pair, "first statements", len(front), *sorted(front))
        first.update(front)
    for rank in ("BUIndependent", "BUAdvance", "BUFree", "BUChain", "BSrWalk"):
        both = {n for n, s in scopes.items() if {rank, "BOThin"} <= s}
        first.update(n for n in both if not (scopes[n] - {n}) & both)
    # A supported rate already mentions thinness of its residual.
    # Check the actual support and every premise separately.
    for target in ("BUIndependent", "BUChain", "BUFree", "BOFades"):
        both = {n for n, s in scopes.items() if {target, "BGeRead"} <= s}
        starts = {n for n in both if not (scopes[n] - {n}) & both}
        print(target, "and BGeRead, innermost declarations", *sorted(starts))
        first.update(starts)
    for term in ("BPfFew", "BPfRate", "BEnMatch", "BEnCompare", "BEnAtDepth", "BEnSmall", "BEnRelative", "BEnAdjacent", "BRcJoint", "BRcSome", "BRcPick", "BRcProduct", "BHwLoss", "BHwGap", "BHwCut", "BHwHigh", "BHwPeaks", "BZkNow", "BZkTail", "BZkChain", "BZkMark", "BXdAll", "BXdSome", "BXdDense", "BPzSmall", "BPzLoss", "BPzBound", "BMcJoint", "BMcCancel", "BMcMark"):
        for target in ("BOThin", "BOFades", "BVPick", "BUIndependent"):
            both = {n for n, s in scopes.items() if {target, term} <= s}
            starts = {n for n in both if not (scopes[n] - {n}) & both}
            print(target, "and", term, "innermost declarations", *sorted(starts))
            first.update(starts)
    definitions = {n for n in first if rows[NS + n][1] == "definition"}
    print("Complete definitions including innermost joint tests")
    for name, body in sorted(bodies(selected | definitions).items()):
        print(name, body)
    print("Innermost joint statements and direct comparisons with all premises")
    selected = (first - definitions) | set(ROUTES) | {
        "bu_reading", "bu_mask", "bu_unique", "bpy_chain", "bsg_meet", "bcu_pick",
        "bu_step", "bge_supply", "bge_layer", "bge_exact", "bge_flip", "bge_points", "bsq_joint", "biv_joint",
        "bsr_match", "bsr_fixed", "bsr_flat", "bcn_descent", "bu_advance", "bcn_marks",
        "bng_square", "bul_down", "bul_axis", "bmd_negative", "bsp_marked", "bng_rough"}
    # Lean's display can abbreviate long types even when all dependencies
    # are recorded. Include the full source statement in those cases.
    extra = bodies({n for n in selected if "⋯" in rows[NS+n][2]}, theorems=True)
    for n in sorted(selected):
        if n in extra:
            print(extra[n])
            continue
        row = rows[NS + n]
        print(n, " ".join(re.sub(r"\b(?:\w+\.)+(\w+)", r"\1", row[2]).split()))
    print("New declarations, statement and proof dependencies")
    tests = {"BUBSD", "BUIndependent", "BUAdvance", "BUFree", "BUChain", "BOThin", "BOFades",
             "BUCoeff", "BGeRead", "BGeRate", "BSrWalk", "BSrMeasure", "BPzSmall", "BPzBound", "BPzLoss",
             "BPzFixed", "BPzWeight", "BPzAt", "BPzMark", "BVPick", "BMcJoint",
             "BMcCancel", "BMcMark", "BMcPeaks", "BClLoss", "BSpColumn"}
    tests.update({"BXdAll", "BXdSome", "BXdHit", "BXdDense", "BSpCut", "BODiv", "BDsPass"})
    tests.update({"BZkNow", "BZkTail", "BZkChain", "BZkMark", "BZkStep", "BZkBox",
                  "BUPoint", "BUSpan", "BUHit", "BULine", "BSqFace", "BSqAt", "BARead"})
    tests.update({"BHwLoss", "BHwFits", "BHwMax", "BHwGap", "BHwCut", "BHwHigh", "BHwPeaks", "BHwResult", "BCeGate", "BCeTotal", "BPgUnit", "BBFactors"})
    tests.update({"BEnMatch", "BEnCompare", "BEnRead", "BEnSquare", "BEnAt",
                  "BEnAdjacent", "BEnRelative", "BEnSmall", "BEnAtDepth", "BEnResult"})
    tests.update({"BRcProduct", "BRcWindow", "BRcFour", "BRcJoint", "BRcPick", "BRcSome", "BRcGap", "BRcResult", "BPySteps", "BCuCorners"})
    tests.update({"BPfRate", "BPfTimes", "BPfCell", "BPfTerm", "BPfFew", "BSmSize",
                  "BOTotal", "BOScan", "BSzFlat", "BUReading"})
    for name in sorted(n for n in scopes if n.startswith(("BPf", "bpf_"))):
        print(name, "type", *sorted(scopes[name] & tests))
        deps = points.lock.closure(rows, NS + name)
        print(name, "closure", *sorted(t for t in tests if NS + t in deps))
    for start in ("BPfFew", "BPfRate", "bpf_independent", "BEnMatch", "BEnCompare", "BEnAtDepth", "BEnSmall", "BEnRelative", "BEnAdjacent", "BRcJoint", "BRcSome", "BRcPick", "BRcProduct", "BHwLoss", "BHwGap", "BHwCut", "BHwHigh", "BHwPeaks", "BZkNow", "BZkTail", "BZkRead", "BZkChain", "BXdAll", "BXdHit", "BXdSome", "BXdDense", "BMcMark", "BMcJoint", "BMcCancel", "BPzAt", "BPzMark", "BPzLoss", "BSrMeasure", "BOFades", "BUIndependent", "BGeRead"):
        for end in ("BUError", "BOThin", "BUFree", "BUPoint", "BUCount", "BUSpan", "CountRead"):
            found = path(rows, start, end)
            if found:
                print(found)


if __name__ == "__main__":
    inspect()
