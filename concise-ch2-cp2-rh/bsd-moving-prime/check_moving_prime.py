"""Audit signed totals with a prime selected at each endpoint.

--build [BMvModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prime-growth"))
import check_prime_growth as supplier
from check_prime_growth import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-moving-prime"
PREFIX = "BMv"
ENTRY, MODEL, RESULT = (NS + n for n in ("bmv_return", "bmv_model", "BMvResult"))
LEDGER_KEY = "prime_growth_summary_sha256"
BSD_LEDGER = "bc64499d05530dbee08ba89c11e4e4ffae0d1c157b5a9640e276e24d0cc64f74"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bmv_gap": ("bmv_saving",),
    "bmv_filter": ("be_column", "be_walk", "bo_layer", "bo_layers", "bu_data", "bu_law", "bu_mask",
                   "bu_reading"),
    "bmv_cells": ("ba_single",),
    "bmv_trace": ("bmv_cells", "bp_swap", "bu_count", "bu_prime", "bu_reading", "bv_first"),
    "bmv_change": ("bmv_delta", "bmv_filter", "bo_layer", "bu_reading"),
    "bmv_hold": ("be_add", "be_more", "be_pos", "be_reduce", "bmv_change", "bo_layer", "bo_signed",
                 "bo_sum_data", "bu_reading"),
    "bmv_cost": ("bds_harmonic_add", "be_mono", "bhc_assoc"),
    "bmv_delta": ("be_diff", "be_extend", "be_factor", "be_mono", "be_more", "be_reduce", "be_short",
                  "be_times", "be_total", "bk_stride", "bo_sum_data", "bpo_diff"),
    "bmv_exchange": ("ba_single",),
    "bmv_identify": ("ba_single", "bk_single", "bk_stride", "bo_sum_data"),
    "bmv_fwd_cost": ("bds_harmonic_add", "be_add", "be_diff", "be_extend", "be_factor", "be_more",
                     "be_pos", "be_reduce", "be_times"),
    "bmv_forward": ("be_after", "be_mono", "be_pos", "be_total", "bk_stride", "bmv_fwd_cost",
                    "bmv_mixed", "bo_signed", "bo_sum_data"),
    "bmv_improve": ("be_total", "bk_stride", "bmv_filter", "bmv_mixed", "bmv_room", "bmv_tight",
                    "bo_layer", "bo_signed", "bo_sum_data", "bu_reading"),
    "bmv_meet": ("be_mono", "bmv_all", "bmv_equiv", "bmv_read", "bo_layer", "bo_sum_data",
                 "bo_supply", "bpy_chain", "bpy_steps", "bu_data", "bu_law", "bu_mask", "bv_forget",
                 "bv_join", "bv_keep", "bv_pick", "bv_witness"),
    "bmv_mixed": ("be_blank", "be_mono", "be_more", "be_prefix", "be_short", "bmv_near", "bmv_pair"),
    "bmv_model": ("bmv_return", "polar_closed", "polar_recover"),
    "bmv_near_back": ("bds_harmonic_add", "be_mono", "be_order", "be_pos", "be_skip"),
    "bmv_near": ("be_stride", "bmv_near_back"),
    "bmv_pair": ("be_mono", "be_pos", "be_stride", "bk_stride", "bmv_near", "bmv_near_back"),
    "bmv_pair_read": ("bmv_exchange", "bmv_from", "bo_layer", "bo_prime", "bo_sum_data", "bo_supply",
                      "bu_data", "bu_law", "bu_mask", "bu_reading", "bu_start"),
    "bmv_from": ("ba_single", "be_total", "bk_stride", "bmv_filter", "bo_exists", "bo_layer",
                 "bo_sum_data", "bsm_end", "bu_reading"),
    "bmv_read": ("bmv_from", "bmv_trace", "bpy_chain"),
    "bmv_result": ("bmv_change", "bmv_equiv", "bmv_exchange", "bmv_gap", "bmv_identify", "bmv_meet",
                   "bmv_pair_read", "bmv_read", "bpg_result", "bu_begin"),
    "bmv_return": ("bmv_result", "polar_select", "bpg_result"),
    "bmv_reverse": ("be_after", "be_more", "be_reduce", "bmv_improve", "bmv_start", "bo_layer",
                    "bo_signed", "bo_sum_data", "bu_reading"),
    "bmv_room": ("bds_harmonic_add", "bp_swap"),
    "bmv_saving": ("bcv_saving", "bds_bound", "bds_harmonic_add", "bgr_initial", "bk_upper",
                   "bsm_charge", "bu_mask", "bv_join", "bv_keep", "bv_map", "count_common_multiple"),
    "bmv_start": ("be_blank", "be_more", "be_prefix", "bmv_hold", "bo_layer", "bu_reading",
                  "row_count_descent"),
    "bmv_equiv": ("bmv_all", "bmv_reverse", "bmv_some", "bo_supply"),
    "bmv_tight": ("bds_harmonic_add", "be_add", "be_diff", "be_extend", "be_factor", "be_mono",
                  "be_more", "be_pos", "be_reduce", "be_times", "bmv_cost"),
    "bmv_all": ("bmv_filter", "bmv_forward", "bo_layer", "bu_reading"),
    "bmv_some": ("be_mono", "bo_layer", "bo_sum_data", "bo_supply", "bu_data", "bu_law", "bu_mask",
                 "bv_join", "bv_keep", "bv_witness"),
}
STATEMENTS = {
    "BMvGap": ("BUCoeff", "Box", "CountDvd", "CountPrime", SUM, "Within", MUL, COUNT),
    "BMvPick": ("BEBox", "BORepeat", "BOTotal", "BUCoeff", "CountDvd", "CountPrime", "Within", MUL),
    "BMvSome": ("BMvPick", ROW, "Within", COUNT),
    "BMvAll": ("BEBox", "BORepeat", "BOTotal", "BUCoeff", "CountDvd", "CountPrime", ROW, "Within",
               MUL, COUNT),
    "bmv_gap": ("BMvGap", "BUMask", SUM, ROW, "Whole", COUNT),
    "bmv_filter": ("BEFilter", "BOData", "BORepeat", "BUCoeff", "BUMask", "Box", "CountDvd",
                   "CountPrime", "Whole", MUL),
    "BMvRead": ("BARead", "BEEq", "BKAt", "BKStride", "BOTotal", SUM),
    "bmv_cells": ("BARead", "BPySteps", SUM),
    "bmv_trace": ("BARead", "BPySteps", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, "Whole"),
    "bmv_change": ("BEBox", "BMvGap", "BORepeat", "BOTotal", "BUCoeff", "BUMask", "CountDvd",
                   "CountPrime", SUM, ROW, "Smaller", "Whole", MUL, COUNT),
    "bmv_hold": ("BEBox", "BMvGap", "BMvPick", "BORepeat", "BOTotal", "BUCoeff", "BUMask", SUM, ROW,
                 "Smaller", "Whole", MUL, COUNT),
    "bmv_cost": (SUM, ROW, "Within", MUL, COUNT),
    "bmv_delta": ("BEBox", "BEFilter", "BOData", "BOTotal", "Box", "CountPrime", SUM, ROW, "Smaller",
                  "Whole", "Within", MUL, COUNT),
    "bmv_exchange": ("BARead", "BMvRead", ROW),
    "bmv_identify": ("BARead", "BMvRead", "BOData", "CountPrime", ROW),
    "bmv_fwd_cost": ("BEBox", "BEEq", "Box", "CountPrime", SUM, "Whole", "Within", MUL, COUNT),
    "bmv_forward": ("BEBox", "BEFilter", "BOData", "BOThin", "BOTotal", "Box", "CountPrime", ROW,
                    "Whole", "Within", MUL, COUNT),
    "bmv_improve": ("BEAfter", "BMvGap", "BMvSome", "BORepeat", "BUCoeff", "BUMask", SUM, ROW,
                    "Whole", "Within", COUNT),
    "BMvMeet": ("BEBox", "BMvRead", "BPySteps", "CountDvd", "CountPrime", ROW, "Within", MUL, COUNT),
    "bmv_meet": ("BMvGap", "BMvMeet", "BOFades", "BUCoeff", "BUIndependent", "BUMask", SUM, ROW,
                 "Whole", COUNT),
    "bmv_mixed": ("BEAfter", "BEBox", "BKAt", "BKStride", "BOData", "CountPrime", SUM, ROW, "Within",
                  MUL, COUNT),
    "bmv_model": ("BMvResult",),
    "bmv_near_back": ("BENear", "CountPrime", SUM, ROW, "Within", MUL, COUNT),
    "bmv_near": ("BEAfter", "BEBox", "BKAt", "BOData", "CountPrime", ROW, "Within", MUL, COUNT),
    "bmv_pair": ("BEAfter", "BEBox", "BKAt", "BKStride", "BOData", "CountPrime", ROW, "Within", MUL,
                 COUNT),
    "BMvPair": ("BARead", "BMvRead", "BORepeat", "BUCoeff", "BUFree", "BUMask", "BUPoint",
                "BVInsert", "CountDvd", "CountPrime", SUM, ROW, "Whole", COUNT),
    "bmv_pair_read": ("BClPair", "BMvPair"),
    "bmv_from": ("BARead", "BMvRead", "BORepeat", "BOTotal", "BUCoeff", "BUMask", "CountDvd",
                 "CountPrime", SUM, ROW, "Whole", MUL, COUNT),
    "bmv_read": ("BMvRead", "BORepeat", "BOTotal", "BPySteps", "BUCoeff", "BUMask", "CountDvd",
                 "CountPrime", ROW, "Whole", MUL, COUNT),
    "BMvResult": ("BARead", "BEBox", "BMvAll", "BMvGap", "BMvMeet", "BMvPair", "BMvRead", "BMvSome",
                  "BOData", "BOFades", "BORepeat", "BOTotal", "BPgResult", "BPySteps", "BUCoeff",
                  "BUIndependent", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Smaller", "Whole",
                  MUL, COUNT),
    "bmv_result": ("BMvResult",),
    "bmv_return": ("BMvResult",),
    "bmv_reverse": ("BMvGap", "BMvSome", "BORepeat", "BOThin", "BUCoeff", "BUMask", SUM, "Whole",
                    COUNT),
    "bmv_room": (SUM, "Within", MUL, COUNT),
    "bmv_saving": ("BUCoeff", "BUMask", "BVOutside", "Box", "CountDvd", SUM, ROW, "Whole", "Within",
                   MUL, COUNT),
    "bmv_start": ("BEAfter", "BMvGap", "BMvSome", "BORepeat", "BUCoeff", "BUMask", SUM, ROW, "Whole",
                  "Within", COUNT),
    "bmv_equiv": ("BMvAll", "BMvGap", "BMvSome", "BOFades", "BUCoeff", "BUMask", SUM, ROW, "Whole",
                  COUNT),
    "bmv_tight": ("BEBox", "BEEq", "Box", SUM, ROW, "Whole", "Within", MUL, COUNT),
    "bmv_all": ("BMvAll", "BOFades", "BUCoeff", "BUMask", "Whole"),
    "bmv_some": ("BMvAll", "BMvSome", "BUMask", ROW, "Whole", COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUChain", "BUIndependent", "BUAdvance", "BVPick",
                     "BOThin", "BOFades", "BUCoeff", "BUMask", "BUPoint")
       for n in ("bmv_near_back", "bmv_near", "bmv_pair", "bmv_mixed", "bmv_tight",
                 "bmv_delta", "bmv_cost", "bmv_room", "BMvRead", "bmv_exchange", "bmv_identify")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BVPick", "BOThin", "BOFades")
       for n in ("BMvGap", "BMvPick", "BMvAll", "BMvSome", "bmv_saving", "bmv_gap",
                 "bmv_filter", "bmv_change", "bmv_hold", "bmv_start", "bmv_improve",
                 "bmv_from", "bmv_some")},
    **{n: CLAIMS + ("BUFree", "BUChain", "BUIndependent", "BUAdvance", "BVPick")
       for n in ("bmv_reverse", "bmv_all", "bmv_equiv", "bmv_forward", "bmv_fwd_cost")},
    **{n: CLAIMS + ("BUIndependent", "BOFades", "BOThin")
       for n in ("BMvMeet", "bmv_cells", "bmv_trace", "bmv_read", "BMvPair")},
    "bmv_meet": CLAIMS,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed prime_growth reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed prime_growth files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bmv_return", "bmv_model")}
DIRECT["bmv_return"] = ("polar_select", "bmv_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bmv_result without the bmv_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed prime_growth kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bpg_result directly. Compare every inherited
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
