"""Audit how the two actual position sums constrain the signed scan.

--build [BPtModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-negative"))
import check_negative as supplier
from check_negative import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-positions"
PREFIX = "BPt"
ENTRY, MODEL, RESULT = (NS + n for n in ("bpt_return", "bpt_model", "BPtResult"))
LEDGER_KEY = "negative_summary_sha256"
BSD_LEDGER = "f6b7db6784dd45e5995bb03b0a340ddadabcca473da37e2f8537384372d5f7fb"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bpt_pair": ("bp_swap",),
    "bpt_exact": ("bp_swap",),
    "bpt_sums": ("ba_single",),
    "bpt_local": ("bor_hit", "bor_loss", "bpt_pair", "bv_reduce", "bv_diff", "bq_grid"),
    "bpt_access": ("bo_layer", "bu_reading", "bpt_local", "bsp_marked", "bsim_away",
                   "bor_rise", "bor_offset", "bv_join"),
    "bpt_scale": ("be_mono", "be_drop", "be_extent", "bq_box_mul"),
    "bpt_wide": ("bpt_exact", "bds_harmonic_add"),
    "bpt_all": ("bor_forward", "bk_at_data", "bpt_exact", "bpt_scale"),
    "bpt_one": ("bor_backward", "bk_at_data"),
    "bpt_test": ("bo_layer", "bu_reading", "bcv_first", "bo_replace", "bpt_all", "bpt_one",
                 "bpt_access", "bpt_wide", "bk_at_data"),
    "bpt_error": ("bor_error", "bpt_exact", "be_both", "bq_box_mul"),
    "bpt_remainder": ("bam_gain", "bpt_exact"),
    "bpt_pole": ("bpo_tangent_scale", "bpo_either", "bpo_pair_ordinate", "bpo_mul"),
    "bpt_spread": ("bor_proportion", "bv_diff", "bv_join"),
    "bpt_align": ("bpt_exact",),
    "bpt_residue": ("bpt_align", "bam_cell", "bv_diff", "bv_null_diff"),
    "bpt_lift": ("bu_clear", "bgd_lift", "bv_cell_move", "bs_neg_sq"),
    "bpt_recover": ("bpt_lift", "bpt_pole", "bpt_residue", "bv_witness", "bv_join"),
    "bpt_fixed": ("bpt_pole", "bpt_spread", "bpt_align", "bpt_pair", "bpt_residue",
                  "bor_pair", "bv_separate", "bam_cell", "bq_grid"),
    "bpt_both": ("bam_cell", "bv_diff", "bv_cell_move", "bq_cell_unique"),
    "bpt_fresh": ("bpt_both", "bcu_points", "bcu_insert"),
    "bpt_same": ("bpt_recover", "bpt_fresh", "bpt_fixed", "bv_witness"),
    "bpt_corners": ("bpt_fixed", "bv_all", "bv_map", "bv_join", "bv_cell_move"),
    "bpt_cube": ("bin_reach", "bin_joint", "bpt_same", "bpt_corners", "bcu_points", "bv_join"),
    "bpt_single": ("bin_reach", "bex_checks", "bin_comparison", "bpt_same", "bpt_fixed",
                   "bpt_corners", "bpt_first", "bcu_points", "bv_join"),
    "bpt_room": ("bv_forget", "bu_closed", "bsim_supply", "bpt_fixed", "bpt_pair", "bpt_wide"),
    "bpt_step": ("bu_span", "bu_closed", "bv_forget", "bpt_room", "bu_replace"),
    "bpt_first": ("bu_mask", "bpo_first", "bpo_one", "bpt_fixed", "bpt_recover"),
    "bpt_rank": ("bo_layer", "bu_reading", "bu_advance", "bv_pick", "bpt_step",
                 "bu_interval", "bu_closed", "bv_forget"),
    "bpt_joint": ("bu_reading", "bo_layer", "bcv_first", "bo_replace", "bpt_all",
                  "bpt_one", "bk_at_data"),
    "bpt_result": ("bng_result", "bpt_sums", "bpt_exact", "bu_mask", "bpt_pole", "bpt_first",
                   "bpt_recover", "bpt_joint", "bcv_first", "bpt_error", "bpt_remainder",
                   "bpt_rank", "bpt_step", "bpt_cube", "bpt_single", "bpt_access", "bpt_same", "bpt_test"),
    "bpt_return": ("polar_select", "bpt_result", "bng_result"),
    "bpt_model": ("bpt_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BPtGap": ("BOrLoss", MUL, SUM, COUNT),
    "BPtMark": ("BPtGap", "BVCell", SUM, ROW),
    "BPtSeen": ("BPtMark", "BPoClear", "BVOutside", "BVAt", "ZRational", "Within", MUL),
    "BPtSmall": ("BPtGap", "BKAt", MUL, "Box", "Within"),
    "BPtMarks": ("BPtMark", "BUCoeff", "BVAt", "Within", SUM),
    "bpt_cube": ("BInPoles", "BInGrid", "BPtMarks", "BVOutside", "BInStack", "BInRead",
                 "BUChain", "BUCoeff", "BPtSeen", "BVFresh", "BVList", "BCuList", "BPoClear"),
    "bpt_single": ("BUIndependent", "BInGrid", "BPtMarks", "BVOutside", "BInStack",
                   "BInRead", "BUCoeff", "BPtSeen", "BVFresh", "BVList", "BCuList", "BPoClear"),
    "BPtRoom": ("BUSpan", "BPtSeen", "BPtMark", "Within", SUM, MUL),
    "BPtStep": ("BUSpan", "BPtRoom"),
    "BPtCheck": ("BUSpan", "BPtSeen", "BPtMark", "BKAt", "Box", MUL, SUM),
    "bpt_sums": ("BPtGap", "BVLeft", "CountRead", MUL, SUM, ROW),
    "bpt_access": ("BVList", "BORepeat", "BUCoeff", "BPtGap"),
    "bpt_error": ("BPtGap", "BKAt", "BOTotal", "Box", MUL, SUM),
    "bpt_remainder": ("BPtGap", "BKAt", "Box", MUL, SUM, "Within"),
    "bpt_test": ("BUCoeff", "BVList", "BORepeat", "BOFades", "BPtSmall"),
    "bpt_pole": ("BUPoint", "BPoAt", "BPoClear", SUM),
    "bpt_same": ("BVList", "BORepeat", "BUCoeff", "BUPoint", "BVFresh", "BPoAt", "BPtSeen"),
    "bpt_first": ("BUIndependent", "BUCoeff", "BPtSeen"),
    "bpt_rank": ("BUIndependent", "BUCoeff", "BVPick", "BULive", "BPtStep", "BORepeat", SUM),
    "bpt_joint": ("BUCoeff", "BORepeat", "BPtRoom", "BOFades", "BPtCheck"),
    "BPtResult": ("BNgResult", "BInGrid", "BPtMarks", "BUIndependent", "BUCoeff", "BOFades", "BPtStep", "BUFree",
                  "BPtSeen", "BPtRoom", "BPtCheck", "BPtSmall", "BPtGap", "BVFresh", "BVPick",
                  "BPoAt", "BPoClear", "BOTotal", "BKAt", "CountRead", "BVLeft"),
    "bpt_return": ("BPtResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member"),
    "bpt_model": ("BPtResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member"),
}
NEITHER = ("BUIndependent", "BUFree", "BOThin", "BOFades", "BUClaim", "BUBSD")
INDEPENDENT = {
    **{name: NEITHER + ("BUPoint", "BVFresh") for name in
       ("BPtGap", "BPtMark", "BPtMarks", "BPtSeen", "BPtSmall", "bpt_sums", "bpt_residue")},
    **{name: NEITHER for name in
       ("BPtRoom", "BPtStep", "BPtCheck", "bpt_fixed", "bpt_fresh", "bpt_same", "bpt_recover",
        "bpt_access", "bpt_error", "bpt_remainder", "bpt_corners")},
    **{name: ("BOThin", "BOFades", "BUClaim", "BUBSD") for name in
       ("bpt_room", "bpt_step", "bpt_first", "bpt_rank")},
    **{name: ("BUFree", "BUIndependent", "BUClaim", "BUBSD") for name in
       ("bpt_test", "bpt_joint")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed negative reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed negative files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bpt_return", "bpt_model")}
DIRECT["bpt_return"] = ("polar_select", "bpt_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bpt_result without the bpt_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed negative kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bng_result directly. Compare every inherited
    # declaration and proof except the previous return and model wrappers,
    # which only occur in the pinned supplier's own kernel.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    supplier.check_predecessors(pinned, statements)


if __name__ == "__main__":
    points.main(BRANCH)
