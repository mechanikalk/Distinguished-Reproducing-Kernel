"""Inspect the two readings and all joint statements in the verified closure."""
from check_uniform_loss import NS, SAVED, points, ROUTES
from review_long import index, review, direct_targets, first_meetings, path, measurements
import re


def inspect():
    review(SAVED)
    rows = index(SAVED)
    first_meetings(rows)
    direct_targets(rows)
    measures = ("BUIndependent", "BUCoeff", "BOFades", "BUlRoot", "BUlBand", "BUlTest", "BUlCommon", "BQtFace", "BQtPair")
    print("Paths in definitions")
    for name in measures:
        for target in ("BUError", "BUPoint", "BUFree", "CountRead", "BODiv", "BOTotal", "BOThin"):
            route = path(rows, name, target)
            if route:
                print(route)
    tests = ("BUPoint", "BVPick", "BUSpan", "BUFree", "BUIndependent", "BCuTrace", "BCuDouble",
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
    for n in sorted(joint):
        if (scopes[n] - {n}) & joint:
            continue
        row = rows[NS + n]
        statement = " ".join(re.sub(r"\b(?:\w+\.)+(\w+)", r"\1", row[2]).split())
        print(row[1], n, statement)
    print("Selected joint theorem statements, including all premises")
    for name in ("bmd_rank", "bws_rank", "bmv_meet", "bsx_joint", "bsx_force", "bjt_pair", "bjt_fixed", "bjt_band",
                 "bqt_exchange", "bqt_face", "bqt_room", "bqt_mix", "bqt_accuracy", "bqt_pair",
                 "bu_step", "bo_replace", "bng_cut", "bmd_negative", "bul_image", "bul_down", "bul_bound", "bul_band",
                 "bul_thin", "bul_axis", "bul_test", "bul_face"):
        print(name, " ".join(rows[NS + name][2].replace(NS, "").split()))
    print("Shared definitions of independence and fading on this coefficient")
    left = points.lock.closure(rows, NS + "BUIndependent")
    right = points.lock.closure(rows, NS + "BOFades") | points.lock.closure(rows, NS + "BUCoeff")
    print(" ".join(sorted(x.removeprefix(NS) for x in left & right if x.startswith(NS))))
    print("Direct statement references and full proof dependencies")
    for name in (*ROUTES, "bul_sign", "bul_width", "BUlResult", *measures):
        key = NS + name
        scope = points.lock.closure(rows, key)
        print(name, "type", [t for t in tests if NS + t in rows[key][4]])
        print(name, "closure", [t for t in tests if NS + t in scope])


if __name__ == "__main__":
    inspect()
