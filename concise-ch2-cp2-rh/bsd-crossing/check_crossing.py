"""Audit descent and crossings on the original running sums.

--build [BCrModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-excursion"))
import check_excursion as supplier
from check_excursion import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-crossing"
SAVED = ROOT / "verification/bsd-crossing"
PREFIX = "BCr"
ENTRY, MODEL, RESULT = (NS + n for n in ("bcr_return", "bcr_model", "BCrResult"))
LEDGER_KEY = "excursion_summary_sha256"
BSD_LEDGER = "df12e3fdfbb05edbb10476b67c214bc4a420479a1d4f30fce7c2801983891ac5"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROUTES = {
    "bcr_return": ("polar_select", "bcr_result", "bex_result"),
    "bcr_model": ("bcr_return", "polar_closed", "polar_recover"),
    "bcr_result": ("bex_result", "bcr_same", "bcr_descend", "bex_descend", "bcr_run",
                   "bsp_split", "bcr_cube", "bcr_bridge", "bcr_test"),
    "bcr_first": ("bk_swap", "bk_div", "bds_stride"),
    "bcr_quot": ("bk_interpolate", "bk_same"),
    "bcr_start": ("bo_next", "bq_box_diff"),
    "bcr_finite": ("bds_finite", "bk_empty"),
    "bcr_edge": ("bcr_neighbors", "bcr_twice"),
    "bcr_pay": ("bcr_gap", "bcr_edge"),
    "bcr_cost": ("bcr_first", "bcr_quot", "bcr_pay", "bcr_three"),
    "bcr_bound": ("bcr_cost", "be_diff"),
    "bcr_begin": ("bcr_finite", "bcr_bound"),
    "bcr_improve": ("bcr_finite", "bcr_bound"),
    "bcr_down": ("bcr_begin", "bcr_improve", "be_reduce"),
    "bcr_descend": ("bcr_start", "bcr_down"),
    "bcr_up": ("bcr_cost", "bcr_finite"),
    "bcr_same": ("bcr_up", "bcr_down"),
    "bcr_cross": ("bk_next", "bmo_loss_cancel", "be_neg"),
    "bcr_run": ("bcr_cross", "bk_next", "be_drop"),
    "bcr_support": ("count_prime_induction", "count_euclid", "bx_block_exists", "bq_box_mul"),
    "bcr_value": ("bsl_column", "bsl_product"),
    "bcr_window": ("bcr_value", "bsl_total", "be_stride", "be_times", "be_reduce"),
    "bcr_lower": ("be_order", "be_skip"),
    "bcr_align": ("bgr_local", "bsp_factor", "bcr_support", "bcr_lower", "bcr_window"),
    "bcr_cube": ("bsl_layer", "bcr_align", "bcr_run", "bcr_descend", "bex_descend"),
    "bcr_zero": ("bo_replace", "bo_begin"),
    "bcr_uniform": ("bcr_zero", "bsl_layer", "bcr_align", "bsl_test", "be_after"),
    "bcr_fixed": ("be_pos", "be_mono"),
    "bcr_test": ("bo_replace", "bcr_uniform", "bcr_fixed"),
    "bcr_bridge": ("bcr_test", "bo_supply", "bo_layer"),
}
PATTERN = ("CountPrime", "CountDvd", "Within", "BOTotal", "BSlSlice", "BEBox", COUNT, MUL)
STATEMENTS = {
    "bcr_return": ("BCrResult",), "bcr_model": ("BCrResult",),
    "BCrResult": ("BExResult", "BUBSD", "BUIndependent", "BUCoeff", "BUMask", "BORepeat",
                  "BOFades", "BOTotal", "Box", "Within", "Smaller",
                  "BCrSmall", "BCrCube", "BCrFixed", SUM, MUL, COUNT),
    "BCrSmall": ("BOScan", "Box", "Within", COUNT, MUL),
    "BCrAfter": ("BOScan", "Within", "BEBox", SUM),
    "bcr_first": ("BOScan", "BODiv", "BKStride", "BOData"),
    "bcr_cost": ("BOScan", "BODiv", "Smaller", "Box", MUL, SUM),
    "bcr_bound": ("BOScan", "BODiv", "BEBox", "Box"),
    "bcr_begin": ("BCrAfter", "BCrSmall", "BODiv"),
    "bcr_improve": ("BCrAfter", "BCrSmall", "BODiv", "Within"),
    "bcr_down": ("BCrSmall", "BODiv", "BOData"),
    "bcr_up": ("BCrSmall", "BODiv", "BOData"),
    "bcr_same": ("BCrSmall", "BORepeat", "BOData"),
    "bcr_descend": ("BCrSmall", "BOFades", "BOData"),
    "bcr_cross": ("BCrSmall", "BExRecur", "BOTotal", "Smaller", "Box"),
    "bcr_run": ("BCrSmall", "BExRecur", "BOTotal", "Smaller", "Within", "Box", SUM, MUL),
    "bcr_support": ("BGrLocal", "BBFactors", "CountDvd", "CountPrime", "Box"),
    "bcr_value": ("BSlSlice", "BSpRough", "CountDvd", "CountPrime", "BKStride", MUL),
    "bcr_align": PATTERN + ("BORepeat", "BUCoeff", "BUMask", "BENear", "BSpRough"),
    "BCrBand": PATTERN, "BCrUniform": PATTERN,
    "BCrCube": ("BCrBand", "Smaller", COUNT, SUM),
    "BCrFixed": ("BCrBand", "Within", COUNT, SUM),
    "bcr_cube": ("BCrCube", "BOFades", "BORepeat", "BUCoeff", "BUMask"),
    "bcr_uniform": ("BCrUniform", "BOThin", "BORepeat", "BUCoeff", "BUMask"),
    "bcr_fixed": ("BCrUniform", "BCrFixed"),
    "bcr_test": ("BCrFixed", "BOFades", "BORepeat", "BUCoeff", "BUMask"),
    "bcr_bridge": ("BCrFixed", "BUBSD", "BUIndependent", "BORepeat", "BUCoeff", "BUMask"),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + GROWTH + ("BUFree", "BSgRealize", "BSgFit") for n in
       ("BCrSmall", "BCrAfter", "bcr_first", "bcr_cost", "bcr_down", "bcr_up", "bcr_same",
        "bcr_cross", "bcr_run", "bcr_support", "bcr_value", "bcr_window", "BCrBand",
        "BCrCube", "BCrUniform", "BCrFixed", "bcr_fixed")},
    **{n: RANK + ("BUFree", "BSgRealize", "BSgFit") for n in
       ("bcr_align", "bcr_cube", "bcr_uniform", "bcr_test", "bcr_descend")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed excursion reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed excursion files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bcr_return", "bcr_model")}
DIRECT["bcr_return"] = ("polar_select", "bcr_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bcr_result without the bcr_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed excursion kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bex_result directly. Compare every inherited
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
