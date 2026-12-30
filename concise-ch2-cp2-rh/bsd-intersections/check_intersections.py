"""Audit intersections of ordered directions and signed divisor totals.

--build [BInModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-poles"))
import check_poles as supplier
from check_poles import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-intersections"
SAVED = ROOT / "verification/bsd-intersections"
PREFIX = "BIn"
ENTRY, MODEL, RESULT = (NS + n for n in ("bin_return", "bin_model", "BInResult"))
LEDGER_KEY = "poles_summary_sha256"
BSD_LEDGER = "6e80f3a71465038cf4b39cae135250ebf7ae5b9c020b7ef0b8558c0fada15abc"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bin_return": ("polar_select", "bin_result", "bpo_result"),
    "bin_model": ("bin_return", "polar_closed", "polar_recover"),
    "bin_result": ("bin_layer_rule", "bin_reach", "bin_seed", "bin_control", "bin_law", "bin_joint", "bin_pair", "bsp_factor"),
    "bin_reach": ("bpo_span", "bin_deepen", NS.removesuffix("RH.") + "rpow_induct"),
    "bin_deepen": ("bin_cross", "bpo_back", "bu_replace", "bcu_secant", "bin_layer_sub"),
    "bin_layer_rule": ("bin_layer_span", "bin_cross", "bcu_secant", "bpo_back"),
    "bin_cross": ("bin_layer_line", "bin_layer_clear", "bin_layer_cases", "bpo_closed"),
    "bin_layer_line": ("bpo_cross", "bpo_vieta", "bin_layer_sum", "bpo_weights"),
    "bin_layer_sum": ("bin_unit_at", "bin_odd_add", "bpo_multiple_mul"),
    "bin_odd_add": ("bpo_crowd_label", "bpo_convert", "bpo_clear_pair"),
    "bin_poles": ("bpo_closed", "bcu_double", "bin_poles_step", "bv_insert"),
    "bin_poles_step": ("bu_replace", "bcu_span", "bcu_lines"),
    "bin_joint": ("bin_poles", "bin_comparison"),
    "bin_seed": ("bin_control", "bp_whole_cube"),
    "bin_control": ("bin_nested", "bin_comparison"),
    "bin_nested": ("bin_nested_side", "bu_replace", "bcu_double", "bpo_closed"),
    "bin_nested_side": ("bcu_outside", "bcu_lines", "bu_nested"),
    "bin_comparison": ("bpo_ratio", "bcu_output", "bin_threshold", "bin_grid", "bin_read"),
    "bin_grid": ("bu_reading", "bu_mask", "bin_label", "bin_rough_first"),
    "bin_weights": ("bin_powers", "bin_insert", "bin_jump", "bin_jump_iff"),
    "bin_powers": ("bin_power_at", "bin_later", "bv_power"),
    "bin_insert": ("bin_insert_at", "bin_later", "bin_follow", "bin_full", "bin_edge"),
    "bin_jump_iff": ("bk_next", "bo_sum_data"),
    "bin_law": ("bin_weights", "bin_delta", "bin_read", "bin_threshold", "bin_fade", "bin_add_total"),
    "bin_delta": ("bin_pass_add", "bin_add", "bsp_diff_scan", "bk_sum"),
    "bin_pass_add": ("bin_data", "bsp_diff_scan"),
    "bin_double": ("bin_early", "bv_power", "bin_add", "bin_at"),
    "bin_threshold": ("bin_double", "bin_prefix", "bin_before"),
    "bin_pair": ("bin_mixed", "bin_square", "bin_mixed_data", "bin_square_data"),
    "bin_mixed_data": ("bin_mixed_change", "bsp_factor_pass", "bo_prime_step"),
    "bin_square_data": ("bv_power", "bo_prime_step"),
    "bin_read": ("bin_face", "bin_face_exists", "bin_visible", "bin_edge", "bin_threshold"),
    "bin_edge": ("bin_edge_step", "bin_linear_pass", "bin_commute", "bin_split", "bb_pass"),
    "bin_edge_step": ("bin_linear_pass", "bin_split"),
    "bin_commute": ("bin_add", "bsp_diff_scan"),
    "bin_face": ("bsl_endpoint", "bin_linear_total", "bin_linear_sum"),
    "bin_visible": ("bin_rough_first", "bin_double", "bin_at"),
    "bin_fade": ("bin_fade_shift", "bin_fade_step", "bin_thin", "bin_add", "bo_replace"),
}
STATEMENTS = {
    "bin_return": ("BInResult",), "bin_model": ("BInResult",),
    "BInResult": ("BPoResult", "BInReach", "BInLayer", POWER, MUL, "BInSeed", "BInControl", "BUClosed", "BPoFamily", "BUFree", "BInJoint", "BInLaw", "BInPair", "BORepeat",
                  "BUChain", "BUCoeff", "BUMask", "Whole", "CountPrime", SUM),
    "BInPass": ("BOScan", SUM, COUNT),
    "BInStack": ("BInPass", SUM),
    "BInFirst": ("Smaller", COUNT),
    "BInLinear": (MUL, SUM),
    "BInEdge": ("CountDvd", "BInLinear", MUL, COUNT),
    "BInFace": ("BOTotal", "BSlSlice", "BSpRough", COUNT, MUL, SUM),
    "BInRead": ("BInFace", "BInEdge", "BInPass", "BODiv", "BInLinear", "CountPrime", POWER, MUL),
    "BInPoles": ("BUChain", "BUFree", "BUClosed", "BUPoint", "BUSpan", "BVInsert", "BPoAt",
                 "BCuDouble", "BPoFamily"),
    "BInGrid": ("CountRead", "BVLeft", "BUCount", "BUCoeff", "BInFace", "BInLinear",
                "BInPass", "BODiv", SUM, MUL),
    "BInLayer": ("BUFree", "BUSpan", "BULine", "BPoFamily"),
    "BInReach": ("BUClosed", "BULive", "BUFree", "BUSpan", "BPoFamily"),
    "bin_reach": ("BInReach", "BUMask", POWER, MUL),
    "bin_layer_rule": ("BInLayer", "BPEven", MUL),
    "bin_layer_line": ("BPoAt", "BPoClear", "BULine", "BPEven", MUL),
    "bin_cross": ("BPoFamily", "BPEven", "BULine", MUL),
    "BInJoint": ("BInPoles", "BVList", "BCuList", "BPoFamily", "BInComparison", SUM, POWER),
    "BInControl": ("BInNested", "BVList", "BCuList", "BPoFamily", "BInComparison", "BUFree",
                   "BUSpan", SUM, POWER),
    "BInNested": ("BUSpan", "BPoFamily", "BUFree", "BUPoint", "BPoAt", "BCuDouble", "BVInsert", SUM),
    "BInSeed": ("BInControl", "BUIndependent", "BPoAt", "BUFree", "BUPoint", "PrimeEquation",
                "NormAt", "BSDCubic", "BUMask", supplier.CUBE, "CountPrime", SUM, MUL),
    "BInLast": ("BInStack", "BInPass"),
    "BInJump": ("BOTotal", SUM, COUNT),
    "BInWeights": ("BInLast", "BInPass", "BInJump", "CountPrime", "CountDvd", POWER, SUM, MUL),
    "BInComparison": ("BPoRatio", "BCuOutput",
                 "BInFirst", "BOTotal", "BInStack", "BInGrid", "BInRead", "BVOutside", "BUCoeff",
                 SUM, MUL, POWER),
    "BInLaw": ("BInWeights", "BInFirst", "BInRead", "BInStack", "BInPass", "BOTotal", "BODiv",
               "BOData", "BOThin", "BOFades", "Smaller", POWER, SUM),
    "BInPair": ("BODiv", "CountPrime", SUM, MUL),
    "bin_threshold": ("BInStack", "BInFirst", "BOTotal", POWER),
    "bin_delta": ("BInStack", "BInPass", "BOTotal", "BODiv", SUM),
    "bin_fade": ("BInStack", "BOFades", "BOThin", "Smaller"),
    "bin_visible": ("BInFace", "BInLinear", "BInFirst", POWER, MUL),
    "bin_poles": ("BInReach", "BUChain", "BInPoles", "BPoFamily", "BVList", "BCuList", POWER),
    "bin_nested": ("BInReach", "BUFree", "BInNested", "BPoFamily", "BVList", "BCuList", POWER),
    "bin_control": ("BUFree", "BInControl", "BUMask"),
    "bin_joint": ("BUChain", "BInJoint", "BUMask"),
}
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + TEST + ("BInPoles", "BUFree", "BPoAt") for n in
       ("BInLast", "BInJump", "BInWeights", "bin_insert", "bin_jump_iff", "bin_powers",
        "bin_weights", "BInPass", "BInStack", "BInFirst", "BInFace", "BInEdge", "BInRead", "BInPair",
        "bin_add", "bin_delta", "bin_commute", "bin_threshold", "bin_edge", "bin_face",
        "bin_visible", "bin_read", "bin_square_data", "bin_mixed_data")},
    **{n: CURVE + ("BUFree", "BInPoles", "BPoAt") for n in ("bin_fade", "bin_law")},
    **{n: TEST + ("BUCoeff", "BInStack", "BInFace", "BOTotal", "BInRead") for n in
       ("BInPoles", "bin_poles", "bin_poles_step")},
    **{n: TEST + ("BUChain", "BUIndependent", "BUCoeff", "BInStack", "BInPoles", "BOTotal")
       for n in ("BInNested", "bin_nested", "bin_nested_side")},
    **{n: ("BUChain", "BUIndependent", "BUFree", "BInPoles", "BInNested")
       for n in ("BInComparison", "bin_comparison")},
    **{n: TEST + ("BUChain", "BUIndependent", "BUCoeff", "BInStack", "BOTotal", "BUMask")
       for n in ("bin_cross", "bin_layer_rule", "BInLayer", "BInReach", "bin_deepen")},
    **{n: TEST + ("BUChain", "BUIndependent", "BUCoeff", "BInStack", "BOTotal")
       for n in ("bin_reach",)},
    "bin_pair": RANK + TEST + ("BInPoles", "BPoAt"),
    "BInGrid": RANK + TEST + ("BUFree", "BInPoles"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed poles reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed poles files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed poles kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
