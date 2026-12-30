"""Audit last proper divisor contributions to signed totals.

--build [BSzModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-intersections"))
import check_intersections as supplier
from check_intersections import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-saturation"
SAVED = ROOT / "verification/bsd-saturation"
PREFIX = "BSz"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsz_return", "bsz_model", "BSzResult"))
LEDGER_KEY = "intersections_summary_sha256"
BSD_LEDGER = "7c7cd85e9687932b61f1f0ebf3ef3c0cb6bed16c700b300feb1fcee9576f7f16"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bsz_return": ("polar_select", "bsz_result", "bin_result"),
    "bsz_model": ("bsz_return", "polar_closed", "polar_recover"),
    "bsz_result": ("bsz_bridge", "bsz_rank", "bsz_pivot", "bsz_law", "bsz_cube", "bin_reach"),
    "bsz_rank": ("bsz_drop", "bsz_meet", "bu_advance", "bu_more", "bu_interval"),
    "bsz_drop": ("bsz_meet", "bu_nested", "bu_replace"),
    "bsz_meet": ("bsz_pivot_flip", "bin_layer_sub", "bhc_assoc"),
    "bsz_pivot": ("bsz_pivot_flip", "bin_reach", "bin_layer_sub"),
    "bsz_pivot_flip": ("bin_cross", "bcu_exchange", "bcu_secant"),
    "bsz_bridge": ("bsz_fades", "bin_supply", "bu_reading"),
    "bsz_law": ("bsz_last", "bsz_totals", "bsz_thin", "bsz_fades", "bin_fade"),
    "bsz_last": ("bsz_copy", "bsz_blank", "bsz_first", "bsz_down", "bin_later"),
    "bsz_fades": ("bsz_thin", "bo_replace"),
    "bsz_thin": ("bsz_small", "bsz_add", "bsz_rest", "bin_thin"),
    "bsz_totals": ("bsz_add", "bk_sum"),
    "bsz_small": ("bsz_weight", "bsz_bound", "bsz_flat_thin"),
    "bsz_bound": ("bsz_bound_cover", "bsz_bound_stop", "bsz_div_step"),
    "bsz_bound_cover": ("bsz_scan_le", "bin_add"),
    "bsz_bound_stop": ("bsz_down", "bsz_first", "bsz_div_step", "count_prime_factor"),
    "bsz_div_step": ("bsz_div_power", "bsz_div_factor", "bsz_div_count"),
    "bsz_div_power": ("bv_power", "bsz_div_le"),
    "bsz_weight": ("bsz_cover", "bsz_scan_le", "bl_fold_scale"),
    "bsz_cover": ("bsz_cover_first", "bsz_cover_step", "bsz_cover_parts"),
    "bsz_cover_step": ("bds_sparse", "bsz_cover_parts", "bsz_scan_le", "bk_sum"),
    "bsz_cover_parts": ("bsz_flat_add", "bsz_flat_space", "bsz_down", "bsp_avoid_more"),
    "bsz_flat_space": ("bsz_flat_mono", "bds_stride"),
    "bsz_down": ("bsz_zero", "bsz_scan_zero"),
    "bsz_cube": ("bsz_grid", "bcu_output"),
    "bsz_grid": ("bsz_escape", "bsz_next", "bsz_offset", "bsz_square", "bin_threshold", "bin_jump_iff", "bu_reading"),
    "bsz_next": ("bin_powers", "bin_insert", "bsz_div_factor"),
    "bsz_offset": ("bsz_weight", "bsz_flat_thin"),
    "bsz_escape": ("bsz_zero", "bin_jump", "bsz_rest"),
    "bsz_square": ("bsz_adjacent", "bin_edge", "bin_powers", "bin_add"),
    "bsz_adjacent": ("bsz_power", "bin_powers", "bin_add"),
    "bsz_power": ("bv_power", "bin_add"),
}
STATEMENTS = {
    "bsz_return": ("BSzResult",), "bsz_model": ("BSzResult",),
    "BSzResult": ("BInResult", "BUBSD", "BUIndependent", "BUChain", "BUCoeff", "BUMask", "BOThin",
                  "BInStack", "BORepeat", "BSzRest", "BSzPivot", "BSzMeet", "BSzDrop", "BSzLaw",
                  "BCuList", "BVOutside", "BSzGrid", POWER, MUL, COUNT, SUM),
    "BSzFlip": ("BULine", "BUFree", "BPoFamily", "BUSpan"),
    "BSzPair": ("BUSpan", "BPoFamily", "BUFree", "BULine"),
    "BSzPivot": ("BSzPair", "BSzFlip", "BPoFamily", "BUFree"),
    "BSzMeet": ("BPoFamily", "BPEven", "CountDvd", "BULine", "BUSpan", COUNT, MUL),
    "BSzDrop": ("BUSpan", "BSzMeet"),
    "bsz_drop": ("BUFree", "BInReach", "BSzDrop"),
    "bsz_rank": ("BUIndependent", "BUChain", "BSzMeet", "BSzDrop", SUM),
    "BSzFlat": ("BOScan", "Within", MUL, COUNT),
    "BSzStop": ("BInPass",),
    "BSzKeep": ("BSzStop",),
    "BSzRest": ("BSzKeep", SUM),
    "BSzGrid": ("CountRead", "BVLeft", "BUCount", "BUCoeff", "BSzStop", "BSzRest", "BInPass", "BOThin", "BSzKeep", "BInJump", SUM, MUL),
    "BSzLaw": ("BAOnes", "BInStack", "BSzStop", "BSzRest", "BSzKeep", "BInLast", "BSzFlat",
               "BORepeat", "BOTotal", "BOThin", "Smaller", "BOFades", SUM),
    "bsz_bridge": ("BUBSD", "BUIndependent", "BUCoeff", "BUMask", "BORepeat", "BInStack",
                   "BSzRest", "BOThin"),
    "bsz_last": ("BSzStop", "BInStack", "BAOnes", "BInLast"),
    "bsz_bound_stop": ("BInStack", "BORepeat", "BSzStop", "Within", POWER, SUM),
    "bsz_cover": ("BAOnes", "BSzFlat", "BSzKeep", "BInStack"),
    "bsz_small": ("BSzFlat", "BOThin", "BSzKeep", "BInStack"),
    "bsz_totals": ("BOTotal", "BSzRest", "BSzKeep", SUM),
    "bsz_fades": ("BOFades", "BOThin", "BSzRest", "BInStack", "BORepeat"),
    "bsz_adjacent": ("BInStack", "CountPrime", POWER, SUM, MUL),
    "bsz_square": ("BInStack", "BBFactors", "CountPrime", POWER, SUM, MUL),
    "bsz_offset": ("BInStack", "BAOnes", "BSzKeep", "BInPass", "BOThin"),
    "bsz_next": ("BInStack", "BSzStop", "BInPass", "CountPrime", POWER),
    "bsz_escape": ("BSzStop", "BInJump", "BSzRest", "CountPrime", MUL),
    "bsz_cube": ("BCuList", "BUCoeff", "BSzGrid", "BVOutside", "BInStack", POWER),
}
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + TEST + ("BPoFamily", "BUFree", "BUSpan") for n in
       ("BSzFlat", "BSzStop", "BSzKeep", "BSzRest", "bsz_last", "bsz_cover", "bsz_bound",
        "bsz_weight", "bsz_totals", "bsz_adjacent", "bsz_square", "bsz_escape")},
    **{n: CURVE + ("BPoFamily", "BUFree", "BUSpan") for n in
       ("BSzLaw", "bsz_small", "bsz_law", "bsz_thin", "bsz_fades", "bsz_offset", "bsz_next")},
    **{n: TEST + ("BUCoeff", "BUIndependent", "BUChain", "BOTotal", "BInStack", "BSzRest")
       for n in ("BSzFlip", "BSzPivot", "BSzPair", "bsz_pivot", "bsz_meet", "bsz_drop")},
    **{n: CURVE + TEST + ("BUFree", "BOTotal", "BInStack") for n in ("BSzMeet", "BSzDrop")},
    "bsz_rank": TEST + ("BUCoeff", "BUCount", "BUMask", "BOTotal", "BInStack", "BSzRest"),
    "BSzGrid": RANK + ("BOFades",) + ("BUFree", "BSzMeet", "BSzDrop"),
    "bsz_grid": RANK + ("BUFree", "BSzMeet", "BSzDrop"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed intersections reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed intersections files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed intersections kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
