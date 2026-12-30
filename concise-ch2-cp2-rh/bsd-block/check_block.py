"""Audit the shared cubic projection, prime recurrences and weighted totals.

--build [BBModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-tail"))
import check_tail as supplier
from check_tail import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-block"
SAVED = ROOT / "verification/bsd-block"
PREFIX = "BB"
ENTRY, MODEL, RESULT = (NS + n for n in ("bb_return", "bb_model", "BBResult"))
LEDGER_KEY = "tail_summary_sha256"
BSD_LEDGER = "196d6cce9cc6430a917c7b696e0cab678ee2e625479faa907ac5c4dc3b32e4d3"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

POWER = NS.removesuffix("RH.") + "rpow_at"
JOINT = NS.removesuffix("RH.")
ROUTES = {
    "bb_result": ("bb_projection", "bb_reflect", "bb_layer"),
    "bb_projection": ("bb_unique", "bb_label", "bb_point", "be_column_multiple",
                      "bo_replace", "bu_omit"),
    "bb_reflect": (JOINT+"ac_dual_iff",),
    "bb_unique": ("row_count_descent", "count_prime_factor"),
    "bb_label": ("bu_prime", "bb_hit", "bu_count", "bv_scan"),
    "bb_point": ("bb_section",),
    "bb_hit": ("bb_section",),
    "bb_section": ("bb_plane", "bb_image", JOINT+"ap_coordinates"),
    "bb_image": ("bb_image_mid", "sight_cubic", "fibre_joint"),
    "bb_return": ("polar_select", "bb_result", "ba_result", "bb_layer"),
    "bb_model": ("bb_return", "polar_closed", "polar_recover"),
    "bb_layer": ("bo_replace", "bb_initial", "bb_bound", "bb_factor", "bb_global",
                 "bb_negligible", "bb_middle", "bb_growth"),
    "bb_growth": ("bb_marks", "bb_lower", "bl_cut"),
    "bb_marks": ("bk_marks", "bu_advance", "bk_margin", "count_common_multiple",
                 "bb_base_rate", "bb_rate"),
    "bb_base_rate": ("bl_prime", "bb_value", "bb_ceiling"),
    "bb_lower": ("bb_lower_step", "bb_lower_count", "count_prime_induction"),
    "bb_rate": ("bb_rate_pass", "bl_power"),
    "bb_initial": ("bb_grid", "bl_bound", "bb_omitted", "bb_value", "bb_ceiling"),
    "bb_bound": ("bb_bound_pass", "bl_power"),
    "bb_global": ("count_common_multiple", "bb_global_through", "bb_global_drop",
                  "bb_global_unit", "bb_combine", "bb_square"),
    "bb_negligible": ("bb_small", "bb_square_root"),
    "bb_middle": ("bl_cut", "bb_middle_after", "bb_middle_half", "be_drop"),
    "bb_factor": ("bb_next", "bb_unit", "bb_kept", "bb_omitted"),
    "bb_next": ("bl_shift", "bb_pass", "bb_cancel", "bb_before"),
    "bb_pass": ("bb_pass_cover", "bb_pass_value", "bb_pass_data"),
    "bb_kept": ("be_column", "bu_prime", "bb_compute", "bb_read", "bb_move"),
    "bb_omitted": ("bu_omit", "bb_read"),
    "bb_read": ("bb_cancel", "bb_lift", "bb_flip", "bb_pad", "bb_strip"),
    "bb_move": ("bb_move_stride", "bb_move_term", "bb_move_scale"),
}
STATEMENTS = {
    "bb_return": ("BBResult",), "bb_model": ("BBResult",),
    "BBResult": ("BAResult", "Whole", "BUMask", "BORepeat", "BUCoeff", "BBLayer",
                 "BBProjection", "BBReflect"),
    "BBProjection": ("BUPoint", "BBSection", "BBHit", "BUHit", "BBEdges", "BBLabel",
                     "BUCoeff", "BOData", "BOAgree", "BOFades"),
    "BBPlane": (JOINT+"ap_value", SUM),
    "BBImage": (JOINT+"ac_recip", SUM, MUL),
    "BBReflect": (JOINT+"ac_recip", SUM),
    "BBSection": ("BBPlane", "BBImage"),
    "BBHit": ("BQCell", "BBSection", "CountDvd", MUL),
    "BBLabel": ("BBHit", "CountRead", SUM, MUL),
    "BBEdges": ("BKStride", "CountPrime", "CountDvd", SUM, MUL),
    "BBLayer": ("BBFactors", "BLWeight", "BBCube", "BBNegligible", "BOFades",
                "BUCoeff", "BBMiddle", "BUIndependent", "BBGrowth"),
    "BBGrowth": ("CountPrime", "CountDvd", "BLWeight", "Within", "BOTotal", "BOScan",
                 "BLRest", "BLIndex", SUM, MUL),
    "BBMiddle": ("BOScan", "BLRest", "BLWeight", "BOTotal", "BLIndex", "Box", SUM, MUL),
    "BBNegligible": ("Within", "BLWeight", "Box", MUL),
    "BBFactors": ("CountPrime", "CountDvd", POWER, MUL),
    "BBLocal": ("CountPrime", POWER, "BLWeight", "Box", MUL),
    "BBRate": (POWER, "BLWeight", "Within", MUL),
    "BBBlock": ("CountDvd", MUL),
    "BBCube": ("Within", MUL),
    "BBValue": ("CountDvd", SUM, MUL),
    "bb_value": ("BUCount", "BUCoeff", "BLWeight", "BBValue", POWER),
    "bb_marks": ("BUMask", "BUIndependent", "BORepeat", "BUCoeff", "BVOutside", "BBRate"),
    "bb_middle": ("BBNegligible", "BOThin", "BBMiddle"),
    "bb_global": ("BBFactors", "BBLocal", "BBCube", "BLWeight"),
    "bb_lower": ("BBFactors", "BBRate", "CountDvd", "Within", "BLWeight"),
    "bb_layer": ("BUMask", "BORepeat", "BUCoeff", "BBLayer"),
}
CLAIMS = supplier.CLAIMS + ("BBLayer",)
READS = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BKMarks")
GROWTH = supplier.GROWTH + ("BBMiddle", "BBNegligible", "BBGrowth")
GENERIC = CLAIMS + READS + GROWTH + ("BUCoeff", "BUCount", "BUMask")
DIRECT = GENERIC + ("BUPoint", "BUHit", "BUError", "BULocal", "BBFactors")
INDEPENDENT = {
    "BBPlane": DIRECT,
    "BBImage": DIRECT + ("BBPlane",),
    "BBReflect": DIRECT + (JOINT+"ac_partner",),
    "BBSection": DIRECT,
    "BBHit": DIRECT,
    "BBLabel": DIRECT + ("BBEdges",),
    "BBEdges": DIRECT + ("BBLabel",),
    "bb_unique": DIRECT + ("BBLabel",),
    "bb_point": CLAIMS + READS + GROWTH + ("BUCoeff", "BBLabel"),
    "bb_label": CLAIMS + READS + GROWTH + ("BBEdges",),
    "BBFactors": GENERIC + ("BLWeight", "BBRate"),
    "BBCube": GENERIC + ("BLWeight", "BBLocal"),
    "BBRate": GENERIC + ("BBFactors",),
    "BBGrowth": CLAIMS + READS + supplier.GROWTH + ("BBRate", "BBMiddle", "BUCoeff"),
    "BBMiddle": CLAIMS + READS + supplier.GROWTH + ("BBNegligible", "BUCoeff", "BBGrowth"),
    "BBNegligible": CLAIMS + READS + supplier.GROWTH + ("BBMiddle", "BBGrowth", "BUCoeff"),
    "bb_factor": CLAIMS + READS + GROWTH + ("BBLocal", "BBRate"),
    "bb_initial": CLAIMS + READS + GROWTH + ("BBRate",),
    "bb_global": GENERIC + ("BBRate",),
    "bb_lower": GENERIC + ("BBCube",),
    "bb_middle": CLAIMS + READS + ("BUCoeff", "BOFades", "BBRate", "BBGrowth"),
    "bb_marks": CLAIMS + GROWTH + ("BBFactors", "BBCube"),
    "bb_growth": CLAIMS + supplier.GROWTH + ("BBMiddle", "BBNegligible"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed tail reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed tail files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed tail kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
