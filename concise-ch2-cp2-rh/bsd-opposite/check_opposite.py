"""Audit simultaneous intervals and sampling on the original row.

--build [BOpModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-inversion"))
import check_inversion as supplier
from check_inversion import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-opposite"
SAVED = ROOT / "verification/bsd-opposite"
PREFIX = "BOp"
ENTRY, MODEL, RESULT = (NS + n for n in ("bop_return", "bop_model", "BOpResult"))
LEDGER_KEY = "inversion_summary_sha256"
BSD_LEDGER = "55b7b98175e9770302d52456a0429710c0f6ce4961d6f4449afc29eca49950b2"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bop_return": ("polar_select", "bop_result", "biv_result"),
    "bop_model": ("bop_return", "polar_closed", "polar_recover"),
    "bop_result": ("biv_result", "bo_replace", "bgr_linear", "bgr_marked", "bop_sample",
                   "bu_advance", "bop_slice", "bop_run"),
    "bop_square": ("be_column_pair", "bv_power"),
    "bop_local": ("bk_marks", "bk_margin", "bsl_first", "bo_prime", "be_column_box", "bop_square"),
    "bop_density": ("bsp_rough_dup", "bds_period", "bds_stride", "bds_cut", "bsp_diff_scan"),
    "bop_grid": ("packet_commute", "bhc_assoc"),
    "bop_pick": ("count_prime_induction", "bop_density", "bsl_prime", "bsl_product",
                 "count_euclid", "bop_grid", "bq_box_mul"),
    "bop_shrink": ("be_order", "be_drop", "be_mono"),
    "bop_spread": ("be_drop", "bq_box_mul"),
    "bop_far": ("be_drop", "be_neg", "be_pos"),
    "bop_choose": ("bds_density", "count_common_multiple", "bop_pick", "bop_far", "bop_shrink"),
    "bop_slice": ("bop_local", "bgr_marked", "bop_choose", "bsl_active", "bmo_slice",
                  "bsl_product", "bop_spread"),
    "bop_cofactor": ("residue_unique", "residue_move"),
    "bop_block": ("count_crt", "bop_cofactor", "residue_add_right", "count_prime_factor"),
    "bop_together": ("bo_supply", "bo_layers", "bop_block"),
    "bop_window": ("bk_next", "bp_grid", "be_plus", "bo_prefix"),
    "bop_line": ("bop_window", "be_drop", "be_mono", "bpo_diff"),
    "bop_run": ("bop_together", "bop_line"),
    "bop_chord": ("bop_window", "bds_harmonic_add", "be_mono"),
    "bop_price": ("bop_grid", "bcr_twice", "be_both"),
    "bop_between": ("bq_box_diff", "be_drop", "be_plus"),
    "bop_cover": ("residue_exists", "residue_add_multiple", "residue_trans"),
    "bop_sample": ("bop_cover", "bop_chord", "bop_price", "bop_between", "be_drop"),
}
SCAN = ("BOScan", "BSpRough", "BAOnes")
LINE = ("BOScan", "BOTotal", "Box", MUL, SUM)
STATEMENTS = {
    "bop_return": ("BOpResult",), "bop_model": ("BOpResult",), "bop_result": ("BOpResult",),
    "BOpResult": ("BIvResult", "Whole", "BUMask", "BUCoeff", "BUIndependent", "BUAdvance",
                  "BORepeat", "BOFades", "BOTotal", "CongruentCount", "BOpSlice", "BOpRun",
                  "Within", "Box", COUNT, MUL, ROW),
    "BOpSlice": ("BSlActive", "BSpAvoid", "Smaller", "Box", "BSlSlice", "BMoFar",
                 "BMoSide", "BOFades", MUL, ROW),
    "BOpRun": LINE + ("BORepeat", "Within", "CongruentCount", ROW, COUNT),
    "bop_local": ("BUMask", "BUCoeff", "BUAdvance", "BORepeat", "BVOutside", "BSlFirst",
                  "Box", SUM, MUL, ROW),
    "bop_square": ("BUCoeff", "BORepeat", "CountPrime", "CountDvd", "Smaller", "Box", MUL),
    "bop_density": SCAN + ("CountPrime", "CountDvd", SUM, MUL),
    "bop_pick": SCAN + ("BBFactors", "BSpAvoid", "BSlFirst", "CountDvd", "Box", MUL, ROW),
    "bop_choose": ("BSlFirst", "BBFactors", "BSpAvoid", "Smaller", "Box", ROW, MUL),
    "bop_slice": ("BUCoeff", "BUMask", "BUAdvance", "BORepeat", "BOpSlice", ROW),
    "bop_block": ("BSpAvoid", "CongruentCount", "Smaller", "Box", SUM, MUL),
    "bop_together": ("BOpSlice", "CongruentCount", "Within", "BORepeat", "Box", SUM, MUL),
    "bop_window": ("BOData", "BOScan", "Box", SUM, MUL),
    "bop_line": LINE + ("BOData", "Within"),
    "bop_run": ("BOData", "BORepeat", "BOpSlice", "CongruentCount", "BOpRun"),
    "bop_chord": LINE + ("BGrLinear",),
    "bop_price": ("Within", SUM, MUL),
    "bop_between": ("Within", "Box", "Whole", SUM, MUL),
    "bop_cover": ("Within", "CongruentCount", SUM, COUNT, ROW),
    "bop_sample": ("BOData", "BGrLinear", "CongruentCount", "BOTotal", "Within", "Box", ROW, MUL),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + GROWTH for n in
       ("bop_grid", "bop_density", "bop_shrink", "bop_spread", "bop_far", "bop_block",
        "bop_cover", "bop_line", "bop_chord", "bop_price", "bop_between", "bop_sample", "BOpRun")},
    **{n: RANK + GROWTH for n in ("bop_square", "bop_pick", "bop_choose")},
    "bop_local": CLAIMS + GROWTH + ("BUIndependent",),
    "bop_slice": CLAIMS + ("BUIndependent",),
    "bop_together": CURVE + CLAIMS,
    "bop_run": CURVE + CLAIMS,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed inversion reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed inversion files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bop_return", "bop_model")}
DIRECT["bop_return"] = ("polar_select", "bop_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bop_result without the bop_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed inversion kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls biv_result directly. Compare every inherited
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
