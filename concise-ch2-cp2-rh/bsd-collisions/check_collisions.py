"""Audit counts of repeated cubic readings on the original row.

--build [BCvModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-opposite"))
import check_opposite as supplier
from check_opposite import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-collisions"
SAVED = ROOT / "verification/bsd-collisions"
PREFIX = "BCv"
ENTRY, MODEL, RESULT = (NS + n for n in ("bcv_return", "bcv_model", "BCvResult"))
LEDGER_KEY = "opposite_summary_sha256"
BSD_LEDGER = "51f830e9ffb75c84d476b646d4e9a6bd31cf8c3a57c1be3088c2f444a9a7916e"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bcv_return": ("polar_select", "bcv_result", "bop_result"),
    "bcv_model": ("bcv_return", "polar_closed", "polar_recover"),
    "bcv_result": ("bop_result", "bcv_first", "bcv_linear", "bcv_slice", "bop_run",
                   "bcv_gaps", "bcv_class", "bo_replace"),
    "bcv_trace": ("bu_prime", "bu_count", "bu_unique"),
    "bcv_prime": ("bcv_trace", "bcv_read", "bcv_total", "bcv_signs", "bcv_conic"),
    "bcv_total": ("bcv_tally", "bcv_rectangle", "bcv_affine", "bcv_two", "bcv_charge", "bcv_balance"),
    "bcv_charge": ("bcv_multiple_cases", "bcv_charge_pair", "bcv_charge_orders", "bcv_third"),
    "bcv_conic": ("bcv_conic_two", "bcv_conic_other", "bqp_partition", "bqp_join"),
    "bcv_conic_other": ("bcv_conic_pack", "bcv_slope_single"),
    "bcv_pair_bound": ("bcv_trace", "bcv_circle", "bcv_shared", "bcv_mirror_signs"),
    "bcv_shared": ("bcv_joint", "bcv_permute", "bcv_at_most_three", "bcv_two", "bcv_rectangle",
                   "bcv_affine", "bcv_reversed", "bcv_other_row", "bcv_ring", "bcv_mirror"),
    "bcv_reversed": ("bcv_reflect", "bcv_probe", "bu_cell"),
    "bcv_circle": ("bcv_circle_read", "bcv_circle_other", "bcv_circle_two", "bqp_partition", "bqp_join"),
    "bcv_circle_other": ("bcv_conic_pack", "bcv_circle_single"),
    "bcv_gain_step": ("be_column_multiple", "bgr_initial", "bq_box_diff"),
    "bcv_gain": ("bcv_gain_step", "bcv_gain_size"),
    "bcv_spread": ("bcv_gain", "count_common_multiple"),
    "bcv_saving": ("bcv_either", "bcv_prime", "bcv_pair_bound", "bcv_nonzero", "bcv_spread"),
    "bcv_sparse_period": ("count_prime_induction", "bop_density", "bop_grid", "bsp_avoid_mul"),
    "bcv_sparse": ("bds_density", "bcv_sparse_period", "bop_shrink", "bds_period", "bds_mono"),
    "bcv_lift": ("bcv_lift_prime", "bcv_lift_retain", "bcv_lift_product", "bx_block_exists"),
    "bcv_iterate": ("bcv_lift", "bcv_sparse", "bcv_rare_zero", "bcv_rare_add"),
    "bcv_often": ("bcv_iterate", "bcv_small", "be_drop"),
    "bcv_first": ("bcv_saving", "bcv_often", "bgr_initial", "bsp_factor_base", "bcr_same"),
    "bcv_room": ("be_drop", "be_skip", "count_common_multiple"),
    "bcv_powers": ("bcv_saving", "bcv_room", "bgr_middle", "bo_prime"),
    "bcv_linear": ("bcv_powers", "bgr_global", "bgr_local", "bsp_factor"),
    "bcv_local": ("bcv_powers", "bsl_first", "bop_square"),
    "bcv_slice": ("bcv_local", "bcv_linear", "bop_choose", "bop_spread", "bsl_active", "bmo_slice"),
    "bcv_gaps": ("bcv_gaps_walk", "be_drop"),
    "bcv_class": ("bcv_gaps", "bop_cover"),
}
PRIME = ("Whole", "CountPrime", "CountDvd", "BUCoeff", "BVNull", "Box", SUM, MUL)
ROW_TEST = ("BUMask", "BUCoeff", "BORepeat", "Whole", ROW)
STATEMENTS = {
    "bcv_return": ("BCvResult",), "bcv_model": ("BCvResult",), "bcv_result": ("BCvResult",),
    "BCvResult": ROW_TEST + ("BOpResult", "BCrSmall", "BGrLinear", "BOpSlice", "BOpRun",
                            "BOFades", "BCvGaps", "BOTotal", "CongruentCount", "Box", COUNT, MUL),
    "BCvValue": ("BVAt", SUM, MUL), "BCvPair": ("BVNull", MUL, SUM),
    "BCvCircle": ("BVAt", MUL, SUM),
    "bcv_charge": ("BCvRow", "BCvTable", "BCvPair", "BCvValue", "CountRead", "Within", MUL, SUM),
    "bcv_conic": ("BCvHit", "CountRead", "BVNull", "Within", "CountPrime", SUM, MUL),
    "bcv_circle": ("BCvRing", "CountRead", "BVNull", "Within", "CountPrime", SUM, MUL),
    "bcv_total": ("BUHit", "BCvHit", "CountRead", "BCvBalance", SUM, MUL),
    "bcv_shared": ("BUHit", "BCvRing", "CountRead", "BCvMirror", SUM, MUL),
    "bcv_prime": PRIME, "bcv_pair_bound": PRIME,
    "bcv_gain": ("BUCoeff", "CountDvd", "CountPrime", "Within", "Box", MUL, SUM),
    "bcv_saving": ("BUMask", "BUCoeff", "Whole", "BVOutside", "CountDvd", "Box", SUM, MUL, COUNT, ROW),
    "bcv_sparse": ("BSpAvoid", "BSpRough", "BAOnes", "BOScan", "Within", COUNT, ROW, MUL),
    "bcv_lift": ("BOData", "BBFactors", "BSpAvoid", "CountDvd", "CountPrime", "Box", MUL),
    "bcv_iterate": ("BBFactors", "CountDvd", "CountPrime", "BCvRare", "Box", MUL, SUM),
    "bcv_often": ("BOData", "BBFactors", "BVOutside", "CountDvd", "Box", "BCrSmall", SUM, MUL),
    "bcv_first": ROW_TEST + ("BCrSmall",), "bcv_powers": ROW_TEST + ("BVOutside", "BGrPower", "Box"),
    "bcv_linear": ROW_TEST + ("BGrLinear",), "bcv_slice": ROW_TEST + ("BOpSlice",),
    "BCvGaps": ("BOTotal", "Box", "Within", COUNT, ROW, SUM, MUL),
    "bcv_gaps": ("BOData", "BCrSmall", "BOThin", "BCvGaps"),
    "bcv_class": ("BOData", "BCrSmall", "BOThin", "BOTotal", "CongruentCount", "Box", MUL, ROW),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + GROWTH + ("BKMarks", "BCrSmall") for n in
       ("bcv_prime", "bcv_pair_bound", "bcv_saving", "bcv_room", "bcv_powers",
        "bcv_linear", "bcv_local")},
    **{n: CURVE + GROWTH for n in
       ("bcv_gaps_walk", "bcv_sparse", "bcv_lift", "bcv_iterate", "bcv_often")},
    "bcv_first": RANK + GROWTH + ("BKMarks", "BGrLinear", "BExRecur"),
    "bcv_slice": RANK + ("BKMarks",),
    "bcv_gaps": CURVE + CLAIMS + ("BOFades", "BGrLinear"),
    "bcv_class": CURVE + CLAIMS + ("BOFades", "BGrLinear"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed opposite reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed opposite files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bcv_return", "bcv_model")}
DIRECT["bcv_return"] = ("polar_select", "bcv_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bcv_result without the bcv_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed opposite kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bop_result directly. Compare every inherited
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
