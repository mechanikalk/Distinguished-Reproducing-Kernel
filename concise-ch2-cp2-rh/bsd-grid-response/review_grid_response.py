"""Review the joint restrictions on a single row, family and depth.

An inventory search for conjunctions can miss compositions or renamed
variables. It does not decide whether the two tests are equivalent.
"""
import json
import re

from check_grid_response import CORE_ENTRY, DIRECT, ENTRY, NS, ROOT, SAVED, points, qualified, require, sha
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
                   "BYpGrowth", "BYpJoint", "BYpEmpty"):
        kernel = {name for name, row in rows.items()
                  if NS+target in row[3 if row[1] == "definition" else 4]}
        source = [(kind, name, location, " ".join(stmt.split()))
                  for kind, name, location, stmt in declarations
                  if name not in {target, "byo_direct", "byo_return", "byo_model"} and re.search(r"\b"+target+r"\b", stmt)]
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
        "bsm_advance": ({"BUAdvance", "BGdPath", "BUCoeff", "BODiv"}, {"BOThin", "BOFades"}),
        "BBLayer": ({"BBGrowth", "BBMiddle", "BOFades", "BUIndependent"}, {"BUClaim"}),
        "bsr_match": ({"BSrMeasure", "BGeRead", "BUIndependent", "BOFades"}, {"BUClaim"}),
        "bu_step": ({"BUClaim", "BUStep", "BUAdvance", "BOThin"}, set()),
        "bmv_meet": ({"BUIndependent", "BOFades", "BMvMeet"}, {"BUClaim"}),
        "BMvPair": ({"BUFree", "BMvRead", "BARead", "BUCoeff"}, {"BUIndependent", "BOFades", "BOThin"}),
        "brc_corners": ({"BUChain", "BCuTrace", "BPySteps", "BUCoeff"}, {"BOFades", "BOThin"}),
        "byp_direct": ({"BYpGrowth", "BOTotal", "BUCoeff"}, {"BOFades", "BOThin", "BUChain"}),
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
                "bu_step", "bu_begin", "bmv_meet", "brc_corners", "BRcJoint", "bym_joint",
                "BMvPair", "bmv_pair_read", "bmv_exchange", "BYdJoint"}
    print("\nKernel references in statements and definitions, with surrounding clauses")
    for target, matches in target_references(rows):
        print(target, len(matches), *(name for _, name, _, _ in matches))
        for kind, name, location, stmt in matches:
            offset = stmt.index(target + " Q e o")
            print(location, kind, name, stmt[max(0, offset-86):offset+108])
            if target in {"BUBSD", "BUClaim", "BUStep", "BUAdvance", "BMvMeet"}:
                selected.add(name)
    for left in ("BUChain", "BUFree", "BUIndependent", "BPySteps", "BCuTrace",
                 "BUAdvance", "BYnMarked", "BYoScan", "BYoRun", "BYpSpan", "BYpAcross"):
        for right in ("BOThin", "BOFades", "BOTotal", "BYnForce", "BEAfter", "BYoTest", "BWnSlope", "BYpQuiet", "BYpCutoff"):
            joint = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(joint), *sorted(joint))
            if right in ("BOThin", "BOFades"):
                selected.update(joint)
    for name, suppliers in sorted(DIRECT.items()):
        for helper in suppliers:
            require(qualified(helper) in rows[NS+name][3], "Missing proof dependency " + helper)
            print(name, "uses", helper)
    for name in ("byp_direct", "byp_fades", "byp_rank", "byp_joint", "byp_return"):
        for target in ("BUIndependent", "BUAdvance", "BUChain", "BUCoeff", "BOThin", "BOFades", "BUBSD",
                       "byp_sub", "byp_effect", "byp_room", "byp_det", "byp_peak", "byp_read", "byd_loss"):
            path = dependency_path(rows, name, target)
            print(name, target, " -> ".join(path) if path else "absent")
    print("\nCandidate statements including their conditions")
    for name, _, _ in joint_clauses(rows, groups):
        selected.add(name)
    for kind, name, location, source in statements():
        if name in selected or location.startswith("bsd-grid-response/"):
            print(location, kind, name)
            print(source)
    print("\nDependencies beyond polar_select, including the direct theorem")
    for name in sorted(core - anchor):
        print(rows[name][1], name)


if __name__ == "__main__":
    inspect()
