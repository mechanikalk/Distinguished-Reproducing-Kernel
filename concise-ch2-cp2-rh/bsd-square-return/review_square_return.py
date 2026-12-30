"""Inspect the two readings and all joint statements in the verified closure."""
from check_square_return import NS, ROOT, SAVED, points, ROUTES, require, sha
from review_long import index, review, direct_targets, first_meetings, path, measurements
import json
import re


def bodies(names):
    """Definition types omit the conjunctions. Read the hash-checked sources."""
    sources = json.loads((SAVED / "summary.json").read_text())["sources"]
    found = {}
    pattern = re.compile(r"^def (\w+) .*?(?=\n\S|\Z)", re.M | re.S)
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


def inspect():
    review(SAVED)
    rows = index(SAVED)
    first_meetings(rows)
    direct_targets(rows)
    # Include the containing statements of the named alternatives.
    # Inspect actual definitions since their types only end in Prop.
    alternatives = ("BUBSD", "BUClaim", "BEQuestion", "BKQuestion", "BLQuestion", "BMoTest",
                    "BRvTest", "BSgClaim", "BUStep", "BVClaim", "BCrFixed", "BSzRest", "BObSmall",
                    "BWnSquare", "BViRead", "BGdRank")
    mentions = {t: sorted(k[len(NS):] for k, row in rows.items()
                           if k.startswith(NS) and NS + t in row[3 if row[1] == "definition" else 4])
                for t in alternatives}
    print("Where the target and the named alternative tests occur")
    for name, refs in mentions.items():
        print(name, *refs)
    uses = set().union(*mentions.values())
    definition_names = {name for name in uses if rows[NS + name][1] == "definition"}
    raw_users = bodies(definition_names)
    print("Complete enclosing definitions and theorem types")
    for name in sorted(uses):
        if name in definition_names:
            print(raw_users[name])
        else:
            print(name, " ".join(rows[NS + name][2].replace(NS, "").split()))
    measures = ("BSqAt", "BSqCheck", "BSqTrials", "BSqFace", "BGbEight", "BGbSplit", "BGbCheck", "BGbAt", "BGbRange", "BGbTail", "BUIndependent", "BUCoeff", "BOFades", "BCeIn", "BCeTrial", "BCeGate", "BCeFit",
                "BCePositive", "BCeTotal", "BCeTally", "BCeList", "BHsBand", "BHsPrefix", "BHsRelative", "BHsArea", "BHsAverage", "BGeRate", "BGeRead", "BGeTerms", "BGePair", "BGeGain")
    print("Paths in definitions")
    for name in measures:
        for target in ("BUError", "BUPoint", "BUFree", "CountRead", "BODiv", "BOTotal", "BOThin"):
            route = path(rows, name, target)
            if route:
                print(route)
    tests = ("BSqAt", "BSqCheck", "BSqTrials", "BSqFace", "BGbEight", "BGbSplit", "BGbCheck", "BGbAt", "BGbRange", "BGbTail", "BGeTerms", "BGeRead", "BGeRate", "BGeResidual", "BGeGain", "BUCount", "BFsInside", "BCeFit", "BCeList", "BCeGate", "BCeTrial", "BCePositive", "BCeTotal", "BCeTally",
             "BUError", "BUHit", "BVMarked", "BPoAt", "BARead", "BGdJump", "BUPoint", "BVPick", "BUSpan", "BUFree", "BUIndependent", "BCuTrace", "BCuDouble",
             "BPyStep", "BSgMeet", "BODiv", "BPySteps",
             "BQtFace", "BQtRoom", "BQtSide", "BPtMark", "BSimRange", "BQtMix", "BKAt", "BQtAccuracy", "BQtPair",
             "BUCoeff", "BORepeat", "BFsKeep", "BMvMeet", "BIcProduct", "BJtMeet", "BJtEstimate", "BJtResult",
             "BUlRoot", "BUlAt", "BUlWidth", "BUlSlots", "BUlTest", "BUlBand", "BUlCommon",
             "BSpRough", "BSmSize", "BClLoss", "BOTotal", "BEBox", "BOThin", "BOFades", "BUClaim", "BUBSD")
    # Expand all innermost comparisons, including conclusions inside
    # packages of simultaneous constraints. A path alone proves no arrow.
    scopes = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    joint = {n for n, names in scopes.items() if {"BUIndependent", "BOThin"} <= names}
    print("All innermost comparisons of independence and thinness")
    first = {n for n in joint if not (scopes[n] - {n}) & joint}
    # A reduction may replace existence of a chain by an advance or a
    # universal exclusion inside one span. Include those first meetings too.
    for name in ("BUAdvance", "BUFree"):
        overlap = {n for n, names in scopes.items() if {name, "BOThin"} <= names}
        first.update(n for n in overlap if not (scopes[n] - {n}) & overlap)
    print("Union of first meetings for independence, advance and freedom", len(first))
    definitions = {n for n in first if rows[NS + n][1] == "definition"}
    selected = {"BSqAt", "BSqCheck", "BSqTrials", "BSqFace", "BSqResult", "BGbEight", "BGbSplit", "BGbCheck", "BGbAt", "BGbRange", "BGbTail", "BGbResult", "BUFree", "BUIndependent", "BOFades", "BOThin", "BCePositive", "BCeTrial",
                "BCeFit", "BCeTotal", "BSpMarked", "BUBSD", "BUStep", "BAComparison",
                "BLRealize", "BLClose", "BBMiddle", "BBGrowth", "BSpSmall", "BSgRealize",
                "BCnSample", "BMvMeet", "BWsRun", "BMdRun", "BPoMoving", "BHsBand", "BHsPrefix", "BHsRelative", "BHsArea", "BHsAverage", "BGeRate", "BGeResidual", "BGeRead", "BGeTerms", "BGePair", "BGeGain", "BFsInside"}
    raw = bodies(definitions | selected)
    for n in sorted(first):
        if n in definitions:
            print(raw[n])
            continue
        row = rows[NS + n]
        statement = " ".join(re.sub(r"\b(?:\w+\.)+(\w+)", r"\1", row[2]).split())
        print(row[1], n, statement)
    print("Additional definitions with all their clauses")
    for name in sorted(selected - definitions):
        print(raw[name])
    print("Selected joint theorem statements, including all premises")
    for name in ("bsq_cutoff", "bsq_late", "bsq_points", "bsq_position", "bsq_earlier", "bsq_recur",
                 "bsq_exact", "bsq_reverse", "bsq_rank", "bsq_joint", "bgb_collapse", "bgb_reverse", "bgb_local", "bgb_range", "bgb_tail", "bgb_solo",
                 "bgb_fit", "bgb_joint", "bgb_rank", "bgb_zero", "bge_supply", "bge_every", "bge_layer", "bge_fresh", "bge_misses", "bge_single", "bge_exact", "bge_points", "bge_pick", "bge_origin",
                 "bge_joint", "bge_rank", "ba_comparison", "ba_two", "bmd_rank", "bws_rank", "bmv_meet", "bsx_joint", "bsx_force", "bjt_pair", "bjt_fixed", "bjt_band",
                 "bqt_exchange", "bqt_face", "bqt_room", "bqt_mix", "bqt_accuracy", "bqt_pair",
                 "bu_step", "bo_replace", "bng_cut", "bmd_negative", "bul_image", "bul_down", "bul_bound", "bul_band",
                 "bul_thin", "bul_axis", "bul_test", "bul_face", "bce_freedom", "bce_hit", "bce_read", "bce_pick",
                 "bce_tally", "bce_transfer", "bce_common", "bce_many", "bce_first", "bce_uniform", "bce_rank",
                 "biv_joint", "bgd_same", "bhs_forced_depth", "bhs_proper", "bhs_detect", "bhs_rank", "bhs_fit",
                 "bhs_mass", "bhs_band", "bhs_relative", "bhs_layer"):
        print(name, " ".join(rows[NS + name][2].replace(NS, "").split()))
    print("Which comparisons use data beyond the double totals?")
    for name in ("BSqAt", "BSqCheck", "BSqTrials", "BSqFace", "BGbEight", "BGbSplit", "BGbCheck", "BGbAt", "BGbRange", "BGbTail", "BGeTerms", "BGeRead", "BGeRate", "BCePositive", "BCeTotal", "BCeFit", "BCeTrial", "BUIndependent", "BOFades"):
        for target in ("BUFree", "BUPoint", "BGdJump", "BARead", "BVMarked", "BPoAt", "BOThin"):
            route = path(rows, name, target)
            if route:
                print(route)
    print("Shared definitions of independence and fading on this coefficient")
    left = points.lock.closure(rows, NS + "BUIndependent")
    right = points.lock.closure(rows, NS + "BOFades") | points.lock.closure(rows, NS + "BUCoeff")
    print(" ".join(sorted(x.removeprefix(NS) for x in left & right if x.startswith(NS))))
    print("Which choices remain in each of the two readings?")
    for n in ("bsq_cutoff", "bsq_late", "bsq_points", "bsq_position", "bsq_earlier", "bsq_recur",
                 "bsq_exact", "bsq_reverse", "bsq_rank", "bsq_joint", "bgb_collapse", "bgb_reverse", "bgb_local", "bgb_range", "bgb_tail", "bgb_solo",
                 "bgb_fit", "bgb_joint", "bgb_rank", "bgb_zero", "bge_supply", "bge_exact", "bge_misses", "bge_points", "bge_pick", "bge_origin", "bge_joint", "bge_rank",
              "bhs_forced_depth", "bhs_proper", "bhs_detect", "bhs_rank", "bhs_fit", "bhs_band", "bhs_layer"):
        scope = points.lock.closure(rows, NS + n)
        print(n, "uses", [name for name in (
            "BUFree", "BCeTrial", "BUChain", "BUIndependent", "BUError", "BUHit", "BUCoeff",
            "BGdJump", "BARead", "BCeFit", "BOTotal", "BOThin", "BOFades", "BUBSD"
        ) if NS + name in scope])
    print("Complete theorem dependencies for bce_freedom, including the result")
    for key in sorted(points.lock.closure(rows, NS + "bce_freedom")):
        if rows[key][1] == "theorem":
            print(key.removeprefix(NS))
    print("Every direct theorem comparison of growth with a chain, an advance or a span exclusion")
    rank_tests = {"BUIndependent", "BUAdvance", "BUFree", "BUChain", "BVPick", "BCeTrial"}
    growth_tests = {"BOThin", "BOFades"}
    for key, row in sorted(rows.items()):
        if row[1] != "theorem":
            continue
        refs = {n[len(NS):] for n in row[4] if n.startswith(NS)}
        if rank_tests & refs and growth_tests & refs:
            print(key.removeprefix(NS), " ".join(row[2].replace(NS, "").split()))
    print("Direct statement references and full proof dependencies")
    for name in (*ROUTES, "BSqResult", "BGbResult", "BGeResult", "BHsResult", *measures):
        key = NS + name
        scope = points.lock.closure(rows, key)
        print(name, "type", [t for t in tests if NS + t in rows[key][4]])
        print(name, "closure", [t for t in tests if NS + t in scope])


if __name__ == "__main__":
    inspect()
