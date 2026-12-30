"""Audit the first and second totals on growing intervals.

--build [BWnModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-collisions"))
import check_collisions as supplier
from check_collisions import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-windows"
SAVED = ROOT / "verification/bsd-windows"
PREFIX = "BWn"
ENTRY, MODEL, RESULT = (NS + n for n in ("bwn_return", "bwn_model", "BWnResult"))
LEDGER_KEY = "collisions_summary_sha256"
BSD_LEDGER = "164b7a8b4a3ad556dd92dc85ba73990d92437936720a369fa9279c1966ebb082"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bwn_return": ("polar_select", "bwn_result", "bcv_result"),
    "bwn_model": ("bwn_return", "polar_closed", "polar_recover"),
    "bwn_result": ("bcv_result", "bu_reading", "bwn_shift", "bwn_chord", "bwn_square",
                   "bwn_same", "bwn_thin", "bwn_slope", "bwn_flat", "bwn_runs",
                   "bcv_first", "bsp_split", "bex_descend", "bo_replace", "bo_supply"),
    "bwn_shift": ("bcv_linear", "bwn_shift_rare", "residue_exists", "bwn_shift_price",
                  "bwn_shift_scan", "bwn_shift_term", "bb_middle_half"),
    "bwn_shift_rare": ("bwn_shift_saving", "bwn_shift_iterate", "bsp_factor"),
    "bwn_shift_saving": ("bcv_saving", "bgr_initial", "bwn_shift_middle", "bwn_shift_power"),
    "bwn_shift_middle": ("bgr_middle_start", "bgr_middle_pass"),
    "bwn_shift_iterate": ("bcv_sparse", "bcv_rare_add", "bwn_shift_lift"),
    "bwn_shift_lift": ("bx_block_exists", "bcv_lift_product", "bcv_lift_retain"),
    "bwn_shift_price": ("bsz_flat_mono",),
    "bwn_shift_scan": ("bk_next",),
    "bwn_chord": ("bop_window", "bo_sum_data"),
    "bwn_square": ("bo_replace", "bop_price", "bwn_square_cover", "bwn_square_error", "bop_between"),
    "bwn_square_cover": ("bwn_root", "bwn_next", "bop_grid"),
    "bwn_cost_data": ("bwn_root", "bwn_root_mono", "residue_unique"),
    "bwn_budget_shrink": ("bwn_budget_floor", "bwn_budget_pair"),
    "bwn_budget_four": ("bwn_budget_block", "bwn_budget_shrink"),
    "bwn_budget_prefix": ("bwn_budget_initial", "bwn_budget_block", "bwn_budget_four"),
    "bwn_budget": ("bwn_budget_prefix", "bwn_cost_data", "bsz_flat_mono", "be_skip"),
    "bwn_price": ("bk_interpolate", "residue_unique", "bo_prefix"),
    "bwn_inverse_single": ("biv_seen", "bwn_inverse_past", "bwn_inverse_scans"),
    "bwn_inverse_remove": ("count_prime_induction", "biv_split", "bwn_inverse_agree",
                           "bwn_inverse_branch", "bwn_inverse_single", "bwn_inverse_stride"),
    "bwn_inverse": ("count_common_multiple", "bwn_inverse_end", "bwn_inverse_remove"),
    "bwn_forward": ("bwn_inverse_scans", "bcr_first", "bk_next"),
    "bwn_transfer": ("bwn_budget", "bcr_finite", "bwn_cost_data", "biv_scan", "bwn_price", "be_drop"),
    "bwn_same": ("bwn_transfer", "bwn_forward", "bwn_inverse"),
    "bwn_slope": ("bop_price", "bwn_next", "bwn_root_le", "bwn_tangent", "be_drop"),
    "bwn_tangent": ("bq_box_diff", "bo_exists"),
    "bwn_thin": ("bop_price", "bq_box_diff", "be_drop"),
    "bwn_flat": ("bwn_flat_price", "bwn_flat_slope"),
    "bwn_runs": ("bcr_cross", "bwn_root"),
}
STATEMENTS = {
    "bwn_return": ("BWnResult",), "bwn_model": ("BWnResult",), "bwn_result": ("BWnResult",),
    "BWnResult": ("BCvResult", "BUClaim", "BUIndependent", "BUMask", "BUCoeff", "BORepeat",
                  "BOFades", "BWnSquare", "BWnShift", "BWnChord", "BWnFlat", "BWnSlope",
                  "BWnRoot", "Within", "Smaller", "BOTotal", "Box", COUNT, ROW, SUM, MUL),
    "BWnShift": ("BOScan", "Box", "Within", COUNT, SUM, MUL),
    "BWnChord": ("BOScan", "BOTotal", "Box", "Within", COUNT, SUM, MUL),
    "BWnRoot": ("Within", COUNT, MUL),
    "BWnCost": ("CountDivision", "BWnRoot", MUL),
    "BWnSquare": ("BOTotal", "Within", "Box", COUNT, MUL),
    "BWnSlope": ("BOScan", "BWnRoot", "Within", "Box", COUNT, MUL),
    "BWnFlat": ("BOTotal", "BWnRoot", "Within", "Box", COUNT, SUM, MUL),
    "bwn_shift": ("BUMask", "BUCoeff", "BORepeat", "Whole", ROW, "BWnShift"),
    "bwn_shift_rare": ("BUCoeff", "BORepeat", "BCvRare", "CountPrime", "CountDvd", "Box"),
    "bwn_shift_saving": ("BUCoeff", "BORepeat", "BVOutside", POWER, "Box"),
    "bwn_chord": ("BOData", "BWnShift", "BWnChord"),
    "bwn_square": ("BOData", "BORepeat", "BWnChord", "BOFades", "BWnSquare"),
    "bwn_budget": ("BWnRoot", "BOScan", "BWnCost", "Within", COUNT, MUL),
    "bwn_price": ("BWnCost", "BWnRoot", "BKStride", "BOScan", "Box"),
    "bwn_inverse": ("BOData", "BODiv", "BOScan", "BKStride", "Box"),
    "bwn_forward": ("BOData", "BODiv", "BOScan", "BKStride", "Box"),
    "bwn_same": ("BOData", "BORepeat", "BWnSlope"),
    "bwn_thin": ("BOData", "BOThin", "BWnFlat"),
    "bwn_slope": ("BOData", "BWnChord", "BWnSlope", "BWnFlat"),
    "bwn_flat": ("BOData", "BWnChord", "BWnSlope", "BWnFlat"),
    "bwn_runs": ("BOData", "BWnFlat", "BCrSmall", "BExRecur", "Smaller", "BWnRoot", "BOTotal", "Box"),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + GROWTH + ("BKMarks", "BExRecur", "BCrSmall") for n in
       ("bwn_shift", "bwn_shift_rare", "bwn_shift_saving")},
    **{n: CURVE + GROWTH + ("BExRecur", "BCrSmall") for n in
       ("BWnSquare", "BWnShift", "BWnChord", "BWnRoot", "BWnCost", "BWnSlope", "BWnFlat",
        "bwn_chord", "bwn_budget", "bwn_forward", "bwn_inverse", "bwn_transfer", "bwn_same",
        "bwn_slope", "bwn_flat")},
    "bwn_square": CURVE + CLAIMS + ("BGrLinear", "BWnSlope", "BWnFlat"),
    "bwn_thin": CURVE + CLAIMS + ("BOFades", "BWnSlope", "BWnChord"),
    "bwn_runs": CURVE + CLAIMS + ("BOFades", "BOThin"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed collisions reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed collisions files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bwn_return", "bwn_model")}
DIRECT["bwn_return"] = ("polar_select", "bwn_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bwn_result without the bwn_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed collisions kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bcv_result directly. Compare every inherited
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
