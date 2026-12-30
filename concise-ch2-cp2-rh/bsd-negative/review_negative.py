"""Inspect joint theorem types separately from the proofs that use them."""
from check_negative import NS, SAVED, points
from review_long import index, review, direct_targets, first_meetings, path


def inspect():
    review(SAVED)
    rows = index(SAVED)
    paired = ("BHqAt", "BHqNew", "BHqStep", "BHqChain", "BHqRank", "BPgPrime", "BPgUnit", "BPgRest",
              "BMvGap", "BMvPick", "BMvSome", "BMvAll", "BMvRead", "BMvPair", "BMvMeet")
    first_meetings(rows)
    direct_targets(rows)
    for start in ("BUIndependent", "BUCoeff", "BOFades", "BClLoss", "BClAt", "BClCheck", "BClPair", "BClOften",
                  "BPySteps", "BPyStep", "BPyBand", "BMdAt", "BMdPeaks", "BMdGrowth", "BMdRun", "BWsSeen", "BWsTogether", "BWsRun", *paired):
        for target in ("BUError", "BUFree", "BODiv", "BOScan", "BOTotal", "BOThin"):
            route = path(rows, start, target)
            if route:
                print(route)
    for name in ("BGdTest", "BGdPath", "BInReach", "BPySteps", "BPyStep", "BPyBand", "BSgMeet",
                 "BClLoss", "BClOften", "BMdAt", "BMdPeaks", "BMdGrowth", "BMdRun", "BWsSeen", "BWsTogether", "BWsRun", *paired):
        scope = points.lock.closure(rows, NS + name)
        print("Definition", name, "uses", [t for t in (
            "BUPoint", "BUSpan", "BUFree", "BUIndependent", "BOThin", "BOFades", "BInReach", "BSgMeet",
            "BGdJump", "BVTally", "BODiv", "BOTotal"
        ) if NS + t in scope])
    print("Dependencies of each proof, including definition bodies")
    names = ("BUChain", "BUIndependent", "BUFree", "BUAdvance", "BUCoeff", "BORepeat",
             "BCnSample", "BCnMark", "BVList", "BClAt", "BClLoss", "BClOften", "BClCheck", "BOThin",
             "BPyBand", "BPyStep", "BPySteps", "BVPick", "BSgMeet", "BGdTest",
             "BMdAt", "BMdPeaks", "BMdGrowth", "BMdRun", "BWsSeen", "BWsTogether", "BWsRun", *paired, "BOFades", "BUClaim", "BUBSD")
    for name in ("bu_step", "biv_joint", "bgd_rank", "broot_each", "blong_pair", "bmag_small",
                 "bob_claim", "bcn_sample", "bcl_sample", "bcn_marks", "bcl_marks", "bcl_check",
                 "bcl_forced", "bcl_select", "bcl_at", "bcl_save", "bcl_often", "bcl_fraction",
                 "bcl_both", "bcl_result", "bpy_full", "bpy_column", "bpy_flip", "bpy_every", "bpy_band",
                 "bpy_select", "bpy_omit", "bpy_step", "bpy_steps", "bpy_chain", "bpy_rank",
                 "bpy_joint", "bpy_tail", "bpy_active", "bpy_result", "bmd_square", "bmd_step",
                 "bmd_down", "bmd_cover", "bmd_family", "bmd_double", "bmd_peaks", "bmd_pay",
                 "bmd_band", "bmd_common", "bmd_extract_bound", "bmd_negative", "bmd_chain", "bmd_rank", "bmd_result",
                 "bws_prefix", "bws_hit", "bws_tail", "bws_across", "bws_together", "bws_restrict",
                 "bws_probe", "bws_window", "bws_detect", "bws_chain", "bws_rank", "bws_result",
                 "bhq_calibrate", "bhq_point", "bhq_offset", "bhq_test", "bhq_single", "bhq_new",
                 "bhq_step", "bhq_chain", "bhq_rank", "bhq_first", "bhq_support", "bhq_result",
                 "bpg_prefix", "bpg_growth", "bpg_change", "bpg_marks", "bpg_balance", "bpg_forced",
                 "bpg_pick", "bpg_witness", "bpg_agree", "bpg_recover", "bpg_result",
                 "bmv_gap", "bmv_filter", "bmv_change", "bmv_hold", "bmv_mixed", "bmv_improve",
                 "bmv_reverse", "bmv_all", "bmv_some", "bmv_equiv", "bmv_cells", "bmv_trace",
                 "bmv_exchange", "bmv_identify", "bmv_from", "bmv_read", "bmv_pair_read",
                 "bmv_meet", "bmv_result",
                 "bng_cut", "bng_rough", "bng_peak", "bng_rate", "bng_linear", "bng_growth",
                 "bng_first", "bng_ladder", "bng_signed", "bng_save", "bng_base", "bng_often",
                 "bng_fraction", "bng_zero", "bng_square", "bng_cell", "bng_joint", "bng_return"):
        closure = points.lock.closure(rows, NS + name)
        print(" ", name, *(n for n in names if NS + n in closure))
    print("Direct local theorems in proof terms, excluding type dependencies")
    for name in ("bpy_chain", "bpy_steps", "bsg_meet", "bws_tail", "bws_across",
                 "bws_restrict", "bws_window", "bws_detect", "bws_chain", "bws_rank",
                 "bhq_offset", "bhq_new", "bhq_chain", "bhq_step", "bhq_rank", "bhq_first", "bhq_support",
                 "bpg_prefix", "bpg_growth", "bpg_change", "bpg_marks", "bpg_balance", "bpg_forced",
                 "bpg_pick", "bpg_witness", "bpg_agree", "bpg_recover",
                 "bmv_gap", "bmv_filter", "bmv_change", "bmv_hold", "bmv_mixed", "bmv_improve",
                 "bmv_reverse", "bmv_all", "bmv_some", "bmv_equiv", "bmv_cells", "bmv_trace",
                 "bmv_exchange", "bmv_identify", "bmv_from", "bmv_read", "bmv_pair_read",
                 "bmv_meet", "bmv_result", "bng_cut", "bng_rough", "bng_peak", "bng_rate", "bng_linear", "bng_growth",
                 "bng_first", "bng_ladder", "bng_signed", "bng_save", "bng_base", "bng_often",
                 "bng_fraction", "bng_zero", "bng_square", "bng_cell", "bng_joint", "bng_result"):
        row = rows[NS + name]
        used = sorted(n[len(NS):] for n in set(row[3]) - set(row[4])
                      if n.startswith(NS) and rows[n][1] == "theorem")
        print(" ", name, *used)
    print("Theorems directly mentioning both a rank and a growth predicate")
    for rank in ("BUIndependent", "BUFree", "BUAdvance"):
        for test in ("BOThin", "BOFades", "BClLoss", "BClAt", "BPyBand", "BPySteps", "BClOften",
                     "BMdGrowth", "BMdRun", "BWsSeen", "BWsTogether", "BWsRun", *paired):
            direct = [n.removeprefix(NS) for n, row in sorted(rows.items())
                      if row[1] == "theorem" and {NS+rank, NS+test} <= set(row[4])]
            print(" ", rank, test, len(direct), *direct)


if __name__ == "__main__":
    inspect()
