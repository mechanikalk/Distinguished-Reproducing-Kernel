"""Audit fixed spans, the two signed positions and the next total.

--build [BSxModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-positions"))
import check_positions as supplier
from check_positions import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-span-tests"
PREFIX = "BSx"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsx_return", "bsx_model", "BSxResult"))
LEDGER_KEY = "positions_summary_sha256"
BSD_LEDGER = "24cf9a2b0f25a2e872d1f25c2848ab16e4147bb65f4fc0113f53109807f626e9"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bsx_self": ("bpt_both",),
    "bsx_exclude": ("bv_witness", "bpo_whole", "bsx_self"),
    "bsx_keep": ("bsx_exclude", "bpt_same", "bv_insert"),
    "bsx_pair": ("bsx_keep", "bpt_same", "bv_insert", "bu_span"),
    "bsx_room": ("bsim_supply", "bpt_pair", "bpt_wide", "bpt_fresh", "bpt_fixed"),
    "bsx_sample": ("bpt_same", "bsx_room", "bv_insert", "bsx_pair"),
    "bsx_free": ("bsx_exclude", "bu_nested"),
    "bsx_step": ("bsx_free", "bsx_keep", "bpt_recover", "bu_span", "bsx_room", "bu_replace", "bsx_sample"),
    "bsx_rank": ("bo_layer", "bu_reading", "bu_advance", "bu_closed", "bv_pick", "bv_forget",
                 "bpo_span", "bu_interval", "bsx_step", "bsx_free", "bpt_fixed", "bu_more", "bpt_recover"),
    "bsx_force": ("bu_old", "bu_reading", "bo_layer", "bcv_first", "bo_replace", "bpt_one"),
    "bsx_growth": ("bsx_force", "bu_reading", "bo_layer", "bo_replace", "bpt_all",
                   "bcv_first", "bsx_sample", "bk_at_data"),
    "bsx_inside": ("bu_closed", "bv_forget", "bsx_room", "bu_replace"),
    "bsx_overlap": ("bsx_inside", "bsx_step", "bv_forget", "bu_closed", "bsx_keep", "bpt_same", "bsx_force",
                    "bsx_room", "bv_insert", "bsx_growth"),
    "bsx_joint": ("bsx_rank", "bv_forget", "bu_closed", "bsx_step", "bsx_growth", "bsx_pair",
                  "bu_old", "bu_replace", "bu_nested", "bsx_force"),
    "bsx_in": ("bor_error", "bk_at_data", "bpt_scale", "bhc_assoc", "bor_scale", "bb_middle_half", "be_drop", "be_plus"),
    "bsx_out": ("bor_error", "bpt_exact", "bk_at_data", "bpt_scale", "bor_scale", "bb_middle_half", "bq_box_diff"),
    "bsx_transfer": ("bo_layer", "bu_reading", "bcv_first", "bsx_in", "bsx_out", "bb_middle_after",
                     "bo_exists", "bo_sum_data"),
    "bsx_cap": ("bor_first_bound", "bor_stride_read", "be_order", "ba_triangle_scan", "be_plus"),
    "bsx_stride": ("bsx_cap", "bk_at_data", "ba_triangle", "be_mono", "bhc_assoc", "bq_box_mul"),
    "bsx_scan": ("bo_start", "bo_next"),
    "bsx_square": ("bsx_scan", "be_square_pair"),
    "bsx_change": ("bk_stride", "bo_sum_data", "be_total", "bsx_square"),
    "bsx_shift": ("bor_error", "bo_sum_data", "bo_signed", "be_both", "bq_box_mul", "be_extent"),
    "bsx_omit": ("bsx_stride", "bsx_shift", "bu_reading", "bo_layer", "bcv_first", "bb_middle_after",
                 "bmv_filter", "bu_count", "bu_prime", "bsx_change", "be_reduce", "be_diff", "be_add"),
    "bsx_result": ("bpt_result", "bsx_omit", "bu_mask", "bo_supply", "bo_more", "bsx_rank", "bsx_joint",
                   "bsx_overlap", "bsx_step", "bsx_self", "bsx_exclude", "bsx_free", "bsx_keep", "bsx_force",
                   "bsx_growth", "bsx_sample", "bsx_transfer"),
    "bsx_return": ("polar_select", "bsx_result", "bpt_result"),
    "bsx_model": ("bsx_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BSxKeep": ("BPtSeen", "BVInsert"),
    "BSxPair": ("BUSpan", "BSxKeep", "BPtSeen", "BVInsert"),
    "BSxStep": ("BSxKeep", "BUSpan", "BSxPair"),
    "BSxSmall": ("BSxPair", SUM, COUNT, "Within", "BPtMark", "BVInsert", "BKAt", MUL, "Box"),
    "bsx_self": ("BPtMark", "BVInsert", SUM),
    "bsx_exclude": ("BSxKeep", "CountPrime"),
    "bsx_free": ("BSxStep", "BUFree", "CountPrime"),
    "bsx_keep": ("BORepeat", "BUCoeff", "BVList", "BUClosed", "BSxKeep", "BPtSeen", SUM),
    "bsx_pair": ("BORepeat", "BUCoeff", "BVList", "BUClosed", "BSxPair", "BPtSeen", "BUSpan", "BVInsert"),
    "bsx_room": ("BVList", "BUClosed", "BUFree", "BPtRoom"),
    "bsx_sample": ("BUCoeff", "BVList", "BUClosed", "BPtSeen", "BUFree", "BSxPair", "BPtMark", "BVInsert", MUL),
    "bsx_step": ("BUCoeff", "BVList", "BUClosed", "BSxStep", "BPtSeen", "BUFree"),
    "bsx_rank": ("BORepeat", "BUCoeff", "BUIndependent", "BVPick", "BSxStep", SUM),
    "bsx_force": ("BORepeat", "BUCoeff", "BSxSmall", "BSxKeep", "BOFades"),
    "bsx_growth": ("BORepeat", "BUCoeff", "BVList", "BUClosed", "BUFree", "BPtSeen", "BOFades", "BSxSmall"),
    "bsx_inside": ("BVPick", "BVInsert", "BUSpan", SUM, "BUClosed", "BPtSeen", "BUFree"),
    "bsx_overlap": ("BSxStep", "BORepeat", "BUCoeff", "BVPick", "BUClosed", "BPtSeen", "BUSpan", "BSxKeep",
                    "BUFree", "BSxSmall", "BPtRoom", "BVInsert", "BOFades"),
    "bsx_joint": ("BORepeat", "BUCoeff", "BUIndependent", "BOFades", "BVPick", "BSxSmall", "BUSpan"),
    "bsx_in": ("BOData", "BCrSmall", "BOTotal", "BPtGap", "BKAt", "Within", "Box", MUL, SUM),
    "bsx_out": ("BOData", "BCrSmall", "BOTotal", "BPtGap", "BKAt", "Within", "Box", MUL, SUM),
    "bsx_transfer": ("BORepeat", "BUCoeff", "BPtGap", "BKAt", "BOTotal", "Within", "Box", MUL, SUM),
    "bsx_cap": ("BOData", "BCrSmall", "BKAt", "BAOnes", "Within", "Box", MUL),
    "bsx_stride": ("BOData", "BCrSmall", "BKAt", "Within", "Box", MUL),
    "bsx_scan": ("BOScan",),
    "bsx_square": ("BKAt", "BKStride", MUL),
    "bsx_change": ("BEFilter", "BOTotal", "BKAt", MUL, SUM),
    "bsx_shift": ("BCrSmall", "BOTotal", "BKAt", "CountDivision", "BEBox", MUL, SUM),
    "bsx_omit": ("BORepeat", "BUCoeff", "BUCount", "BOTotal", "BEBox", "BKAt", "CountDivision", "Within", "Box", MUL, SUM),
    "BSxResult": ("BPtResult", "BUCount", "BEBox", "CountDivision", "BORepeat", "BUCoeff", "BUIndependent", "BOFades", "BVPick", "BUClosed",
                  "BUFree", "BPtSeen", "BUSpan", "BSxKeep", "BSxPair", "BSxSmall", "BSxStep", "BPtMark", "BVInsert",
                  "BPtGap", "BKAt", "BOTotal", "Box"),
    "bsx_return": ("BSxResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member"),
    "bsx_model": ("BSxResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member"),
}
NEITHER = ("BUIndependent", "BUFree", "BOThin", "BOFades", "BUClaim", "BUBSD")
INDEPENDENT = {
    "bsx_self": NEITHER + ("BUPoint", "BVFresh", "BVList", "BUCoeff", "BUClosed"),
    "bsx_exclude": NEITHER + ("BUPoint", "BVFresh", "BVList", "BUCoeff", "BUClosed"),
    "bsx_free": ("BVList", "BVPick", "BUCoeff", "BORepeat", "BUIndependent", "BOThin", "BOFades"),
    "BSxKeep": NEITHER + ("BUPoint", "BVFresh", "BUSpan"),
    **{name: NEITHER for name in
       ("BSxPair", "BSxStep", "BSxSmall", "bsx_keep", "bsx_pair",
        "bsx_in", "bsx_out", "bsx_transfer", "bsx_cap", "bsx_stride", "bsx_scan",
        "bsx_square", "bsx_change", "bsx_shift", "bsx_omit")},
    **{name: ("BOThin", "BOFades", "BUClaim", "BUBSD") for name in
       ("bsx_room", "bsx_sample", "bsx_step", "bsx_rank", "bsx_inside")},
    "bsx_force": ("BUFree", "BUIndependent", "BVPick", "BUClaim", "BUBSD"),
    "bsx_growth": ("BUIndependent", "BVPick", "BUClaim", "BUBSD"),
    **{name: ("BUClaim", "BUBSD") for name in ("bsx_overlap", "bsx_joint")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed positions reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed positions files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bsx_return", "bsx_model")}
DIRECT["bsx_return"] = ("polar_select", "bsx_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bsx_result without the bsx_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed positions kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bpt_result directly. Compare every inherited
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
