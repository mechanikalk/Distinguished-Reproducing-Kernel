"""Audit strict saturation and signed power bounds for divisor totals.

--build [BMoModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-saturation"))
import check_saturation as supplier
from check_saturation import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-moments"
SAVED = ROOT / "verification/bsd-moments"
PREFIX = "BMo"
ENTRY, MODEL, RESULT = (NS + n for n in ("bmo_return", "bmo_model", "BMoResult"))
LEDGER_KEY = "saturation_summary_sha256"
BSD_LEDGER = "4abe6e0a6ee2ccc035748b50d31fca193def8329c0d716df2ab502bfbb276024"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bmo_return": ("polar_select", "bmo_result", "bsz_result"),
    "bmo_model": ("bmo_return", "polar_closed", "polar_recover"),
    "bmo_result": ("bmo_bridge", "bmo_rank", "bmo_read", "bmo_reflect", "bmo_distinguish", "bmo_slice", "bsl_active"),
    "bmo_bridge": ("bmo_test", "bmo_reach"),
    "bmo_test": ("bu_step", "bu_advance", "bmo_rank", "bmo_read", "bo_replace"),
    "bmo_distinguish": ("bmo_same",),
    "bmo_same": ("bpo_denominator", "bpo_odd_square", "bp_square_distance", "bin_layer_sub"),
    "bmo_reach": ("bin_reach",),
    "bmo_rank": ("bu_advance", "bu_more", "bmo_free"),
    "bmo_free": ("bmo_after", "bu_interval", "bmo_split_interval"),
    "bmo_after": ("bu_replace", "bu_nested", "bu_span"),
    "bmo_reflect": ("bmo_deep_test", "bin_layer_sub"),
    "bmo_deep_test": ("bin_cross", "bcu_secant", "bcu_lines"),
    "bmo_read": ("bmo_value", "bmo_gap_data", "bmo_law", "bpo_positive", "bo_prime", "bu_omit",
                 "bsl_copy", "bsl_total", "bsl_layer", "bsp_split"),
    "bmo_value": ("bv_power", "bmo_align", "bsl_value", "bsl_column"),
    "bmo_slice": ("bmo_law", "bo_replace"),
    "bmo_law": ("bmo_swing", "bmo_far", "bmo_down", "bmo_loss_uniform", "bmo_loss",
                "bmo_ordered", "bsz_thin"),
    "bmo_swing": ("bmo_budget", "bmo_cost", "bds_sparse", "bds_filter", "bds_split", "bds_orient"),
    "bmo_budget": ("bmo_order", "bmo_square"),
    "bmo_cost": ("bmo_hits", "bmo_charge", "bmo_step"),
    "bmo_charge": ("bmo_at", "bds_beyond"),
    "bmo_at": ("bmo_endpoint", "bmo_max", "bmo_scale"),
    "bmo_step": ("bmo_step_rise", "bmo_step_cut", "bmo_mono"),
    "bmo_far": ("bds_finite", "bmo_mono", "bmo_live"),
    "bmo_down": ("bmo_side", "bmo_order", "bmo_square", "bds_box"),
    "bmo_loss": ("bmo_loss_uniform", "bmo_loss_not"),
    "bmo_ordered": ("bmo_separate", "bmo_loss_not"),
    "bmo_loss_uniform": ("bmo_separate", "bmo_loss_first", "bsz_add", "bsz_pos"),
    "bmo_separate": ("bmo_loss_chain", "bmo_loss_step", "bo_last"),
    "bmo_loss_chain": ("bmo_loss_div", "bsz_div_scan", "bsz_scan_zero"),
    "bmo_loss_step": ("bmo_loss_square", "bmo_loss_totals", "bmo_loss_cancel"),
    "bmo_loss_square": ("bmo_loss_interval", "bmo_loss_prefix", "bmo_loss_stride"),
}
STATEMENTS = {
    "bmo_return": ("BMoResult",), "bmo_model": ("BMoResult",),
    "BMoResult": ("BSzResult", "BUBSD", "BMoTest", "BUIndependent", "BUChain", "BUMask", "BUCoeff",
                  "BMoMeet", "BMoPart", "BMoGap", "BMoLaw", "BMoRead", "BMoFar", "BMoSide", "BOFades", "BORepeat",
                  "BSlSlice", "BODiv", "BUClosed", "BPoFamily", "BUProper", POWER, MUL, COUNT, SUM),
    "BMoTest": ("BOThin", "BUCoeff", "BORepeat", "BUChain", "BULive", "BMoMeet", "BUSpan", "BMoGap", "BODiv"),
    "bmo_bridge": ("BUBSD", "BUMask", "BMoTest", "CountPrime", POWER, MUL, SUM),
    "BMoPart": ("BPoFamily",),
    "BMoSplit": ("BUClosed", "BUProper", "BMoPart"),
    "BMoMeet": ("BUProper", "BMoPart", "BUClosed", "BMoSplit"),
    "bmo_rank": ("BInReach", "BUIndependent", "BMoMeet", "BUChain", "BUSpan", "BULive", SUM),
    "bmo_after": ("BInReach", "BUFree", "BUProper", "BUSpan", "BMoSplit"),
    "bmo_same": ("BPoFamily", "CountPrime", COUNT, MUL),
    "bmo_distinguish": ("BMoPart", "BMoGap", "BMoRead", COUNT, MUL),
    "bmo_reflect": ("BPoFamily", "BMoPart", "BUClosed", "BUProper", MUL),
    "BMoGap": ("BKStride", "BSlSlice", SUM),
    "BMoRead": ("BOData", "BMoLaw", "BMoGap", "BKStride", "BSpRough", "BKAt", "BOTotal", "BOFades", MUL, SUM),
    "bmo_value": ("BBFactors", "BODiv", "BMoGap", "BSpRough", "BKStride", POWER, MUL),
    "bmo_read": ("BUCoeff", "BUMask", "BORepeat", "BODiv", "BMoRead", POWER, MUL, SUM),
    "BMoLaw": ("BOThin", "BODiv", "BMoFar", "BMoSide", "BOData", "BOAgree", "BOFades", "BInStack",
               "BSzRest", "BMoLossAt", "BMoLoss", "BORepeat", "Within"),
    "bmo_slice": ("BSlActive", "BSlSlice", "BMoLaw", "BMoFar", "BMoSide", "BOFades"),
    "BMoHigh": ("BOTotal", "Smaller", "Within", POWER, MUL, COUNT),
    "BMoCap": ("Within", POWER, COUNT),
    "BMoCharge": ("Within", POWER, COUNT, MUL),
    "BMoSwing": ("BOTotal", "Smaller", "BMoHigh", SUM, MUL),
    "BMoFar": ("BOTotal", "Within", "Smaller", POWER, MUL, SUM, COUNT),
    "BMoSide": ("BOTotal", "Within", "BMoCap", POWER, MUL, SUM, COUNT),
    "bmo_down": ("BMoFar", "BMoSide", "BOThin"),
    "bmo_swing": ("BOThin", "BODiv", "BMoSwing"),
    "BMoLossAt": ("BOTotal", "Within", SUM, MUL, COUNT),
    "BMoLoss": ("BMoLossAt", COUNT),
    "bmo_ordered": ("BOData", "BOFades", "Within", "BOAgree"),
    "bmo_separate": ("BOData", "BOFades", "BORepeat", "BMoLossAt", SUM),
    "bmo_loss_uniform": ("BInStack", "BAOnes", "BOFades", "BORepeat", "BSzRest", "BMoLossAt"),
    "bmo_loss": ("BInStack", "BOFades", "BORepeat", "BSzRest", "BMoLoss"),
}
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + TEST + ("BUFree", "BSzRest", "BMoMeet") for n in
       ("BMoGap", "bmo_value", "bmo_align", "bmo_gap_data")},
    **{n: TEST + ("BUCoeff", "BUCount", "BUMask", "BOTotal", "BMoGap", "BMoLaw") for n in
       ("BMoPart", "BMoSplit", "BMoMeet", "bmo_rank", "bmo_after", "bmo_reflect", "bmo_same")},
    **{n: CURVE + TEST + ("BUFree", "BMoMeet", "BMoGap") for n in
       ("BMoCap", "BMoHigh", "BMoCharge", "BMoSwing", "BMoFar", "BMoSide", "BMoLoss", "BMoLossAt",
        "bmo_step", "bmo_cost", "bmo_budget", "bmo_loss_square")},
    **{n: CURVE + ("BUFree", "BMoMeet", "BMoGap") for n in
       ("BMoLaw", "bmo_law", "bmo_loss", "bmo_ordered", "bmo_swing", "bmo_far", "bmo_down",
        "bmo_separate", "bmo_slice")},
    "BMoRead": RANK + ("BUFree", "BUCoeff", "BMoMeet"),
    "bmo_read": RANK + ("BUFree", "BMoMeet"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed saturation reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed saturation files")
    return sources


# Some of these suppliers also occur inside the older results.
# Require their actual use at the new comparison, too.
DIRECT = {
    "bmo_return": ("polar_select", "bmo_result"),
    "bmo_result": ("bsl_active", "bmo_distinguish", "bmo_bridge", "bmo_reflect"),
    "bmo_read": ("bsl_total", "bo_prime", "bu_omit", "bsp_split", "bsl_copy", "bmo_value"),
    "bmo_test": ("bu_step", "bmo_read", "bmo_rank"),
    "bmo_value": ("bmo_align", "bsl_column", "bv_power"),
}


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed saturation kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
