"""Inspect joint theorem types separately from the proofs that use them."""
from check_depth_mass import NS, SAVED, points
from review_long import index, review, direct_targets, first_meetings, path


def inspect():
    review(SAVED)
    rows = index(SAVED)
    first_meetings(rows)
    direct_targets(rows)
    for start in ("BUIndependent", "BUCoeff", "BOFades", "BClLoss", "BClAt", "BClCheck", "BClPair",
                  "BPySteps", "BPyStep", "BPyBand", "BMdAt", "BMdPeaks", "BMdGrowth", "BMdRun"):
        for target in ("BUError", "BUFree", "BODiv", "BOScan", "BOTotal", "BOThin"):
            route = path(rows, start, target)
            if route:
                print(route)
    for name in ("BGdTest", "BGdPath", "BInReach", "BPySteps", "BPyStep", "BPyBand", "BSgMeet", "BMdAt", "BMdPeaks", "BMdGrowth", "BMdRun"):
        scope = points.lock.closure(rows, NS + name)
        print("Definition", name, "uses", [t for t in (
            "BUFree", "BUIndependent", "BOThin", "BOFades", "BInReach", "BSgMeet", "BODiv", "BOTotal"
        ) if NS + t in scope])
    print("Dependencies of each proof, including definition bodies")
    names = ("BUChain", "BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BORepeat",
             "BCnSample", "BCnMark", "BVList", "BClAt", "BClLoss", "BClCheck", "BOThin",
             "BPyBand", "BPyStep", "BPySteps", "BVPick", "BSgMeet", "BGdTest",
             "BMdAt", "BMdPeaks", "BMdGrowth", "BMdRun", "BClOften", "BOFades", "BUClaim", "BUBSD")
    for name in ("bu_step", "biv_joint", "bgd_rank", "broot_each", "blong_pair", "bmag_small",
                 "bob_claim", "bcn_sample", "bcl_sample", "bcn_marks", "bcl_marks", "bcl_check",
                 "bcl_forced", "bcl_select", "bcl_at", "bcl_save", "bcl_often", "bcl_fraction",
                 "bcl_both", "bcl_result", "bpy_full", "bpy_column", "bpy_flip", "bpy_every", "bpy_band",
                 "bpy_select", "bpy_omit", "bpy_step", "bpy_steps", "bpy_chain", "bpy_rank",
                 "bpy_joint", "bpy_tail", "bpy_active", "bpy_result", "bmd_square", "bmd_step",
                 "bmd_down", "bmd_cover", "bmd_family", "bmd_double", "bmd_peaks", "bmd_pay",
                 "bmd_band", "bmd_common", "bmd_extract_bound", "bmd_negative", "bmd_chain", "bmd_rank", "bmd_return"):
        closure = points.lock.closure(rows, NS + name)
        print(" ", name, *(n for n in names if NS + n in closure))
    print("Theorems directly mentioning both a rank and a growth predicate")
    for rank in ("BUIndependent", "BUFree", "BUAdvance"):
        for test in ("BOThin", "BOFades", "BClLoss", "BClAt", "BPyBand", "BPySteps", "BClOften", "BMdGrowth", "BMdRun"):
            direct = [n.removeprefix(NS) for n, row in sorted(rows.items())
                      if row[1] == "theorem" and {NS+rank, NS+test} <= set(row[4])]
            print(" ", rank, test, len(direct), *direct)


if __name__ == "__main__":
    inspect()
