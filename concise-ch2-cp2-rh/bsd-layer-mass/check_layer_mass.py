"""Check the mass of actual divisor layers.

--build [BYwModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gc
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-square-descent"))
import check_square_descent as supplier
from check_square_descent import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-layer-mass"
PREFIX = "BYw"
ENTRY, MODEL, RESULT = (NS + n for n in ("byw_return", "byw_model", "BYwResult"))
CORE_ENTRY = NS + "byw_direct"
LEDGER_KEY = "square_descent_summary_sha256"
BSD_LEDGER = "98913227dea7e16813d8f2698d1d5023159d827f3fddf39ec5ad1a8263ccbc1f"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


STATE = NS.removesuffix("RH.")
DIRECT = {
    "byw_prime_cost": ("bpy_column", "bpy_full", "bo_prime", "bu_reading"),
    "byw_prime": ("byw_prime_cost", "bmo_loss_cancel", "bds_bound"),
    "byw_price": ("bmo_loss_cancel", "be_mono"),
    "byw_join": ("byq_separate", "byq_add", "byq_stride", "bwy_scan"),
    "byw_step": ("byw_prime", "byw_join", "byw_more", "byw_price", "bsp_factor"),
    "byw_blocks": ("count_prime_induction", "byw_debt_square", "byw_debt_step", "byw_start", "byw_step"),
    "byw_extend": ("byq_tail_scale", "byw_more", "byw_root_order", "be_order"),
    "byw_progression": ("byw_mark_gap", "bds_harmonic_add"),
    "byw_charge": ("byw_charge_one", "byw_charge_root"),
    "byw_cell_swap": ("bk_swap", "byw_cell_rows", "byw_cell_cols", "bqr_scan"),
    "byw_cell_rule": ("byw_cell_idle", "byw_cell_sum", "byw_charge"),
    "byw_transpose": ("byw_cell_rule", "byw_cell_swap"),
    "byw_average": ("byw_transpose", "byw_budget", "byw_average_length", "byw_average_end"),
    "byw_pack": ("byw_single", "byw_combine", "byw_half", "byq_image_unique", "byq_add",
                 "byq_image_fresh", "byq_le", "bwy_scan"),
    "byw_stretch": ("byw_fourth_above", "byq_tail"),
    "byw_tail": ("byp_band", "byp_lift", "byq_base", "byw_stride", "byw_lengths", "byw_blocks",
                 "byw_extend", "byw_pack", "byw_stretch", "count_common_multiple"),
    "byw_rough_cover": ("byw_lesser", "bcl_parts", "bng_opposite", "bng_keep"),
    "byw_rough_loss": ("byw_rough_slope", "byw_rough_rate", "bmd_extract_cut"),
    "byw_support": ("byw_rough_loss", "byw_factors", "byw_filters", "byw_agree", "bnp_power_pick"),
    "byw_keep": ("bu_omit", "blj_conflict"),
    "byw_large": ("byw_power_gain", "byp_large"),
    "byw_shift": ("be_column_pair", "byw_shift_add"),
    "byw_first": ("blj_first", "blj_conflict"),
    "byw_base": ("byw_first", "byw_large", "byw_shift", "byw_allowance", "byw_turn", "byw_side"),
    "byw_lift_pair": ("bpy_full", "bv_power", "bwy_pay_exact"),
    "byw_lift_step": ("byw_lift_pair", "byw_lift_charge", "byw_lift_force", "byw_lift_omit"),
    "byw_lift": ("byw_lift_step", "bu_mask"),
    "byw_fixed": ("byw_keep", "byw_gt_four", "byw_lift", "byw_base", "bsp_earlier", "byw_red"),
    "byw_all": ("bsp_earlier", "byw_fixed"),
    "byw_cross": ("bcr_run", "bmd_pay"),
    "byw_core": ("byw_tail", "byw_loss", "byw_support", "byw_all", "byw_fixed", "byw_cross", "byw_cross_hit",
                 "bo_replace", "bsp_layer", "byq_pay"),
    "byw_direct": ("polar_select", "byw_core", MEMBER),
    "byw_axis": ("bul_axis",),
    "byw_face": ("bu_advance", "bu_interval", "bqt_pair", "bxq_grid", "byw_keep", "bv_join"),
    "byw_extract": ("byu_extract",),
    "byw_full": ("bnp_power_pick", "bsp_factor"),
    "byw_joint": ("byw_full", "byw_axis", "byw_extract", "byw_face", "byu_supply", "be_after"),
    "byw_return": ("byw_direct", "byw_joint", "byv_core", "byv_joint", MEMBER),
}
ROUTES = {
    "byw_direct": ("polar_select", "byw_tail", "byw_pack", "byw_average", "byw_progression",
                   "byw_budget", "byw_prime", "byw_blocks", "byw_support", "bnp_power_pick",
                   "byw_rough_loss", "byw_cross", "byq_pay", "byw_shift", "byw_fixed", "byw_lift",
                   "byw_large", "byp_large", "byw_gt_four", "bu_omit", "BOFades", "BUCoeff"),
    "byw_joint": ("bqt_pair", "BQtFace", "byu_extract", "bv_forget", "byu_supply", "bul_axis"),
    "byw_return": ("byw_direct", "byw_joint", "byv_joint", "BUBSD", "BUClaim", "bu_step"),
    "byw_model": ("byw_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYwFee": ("BYwPart", "BWnRoot", "CountDvd", MUL, SUM, ROW),
    "BYwDebt": ("BOScan", "BYwFee"),
    "BYwLine": ("BYwDebt", MUL, SUM, COUNT),
    "BYwGain": ("BYqPart", "BYqImage", "BOScan", "Within", MUL),
    "byw_prime": ("BUMask", "BORepeat", "BUCoeff", "BWnRoot", "BSmSize", "CountPrime"),
    "byw_blocks": ("BYwDebt", "BYwScale", "BYqMass", "BORepeat", "BUCoeff", "BSpAvoid"),
    "byw_pack": ("BYwLine", "BYwDebt", "BYqPart", "BSpRough", "BSmSize", "BOScan"),
    "byw_tail": ("BUCoeff", "BORepeat", "BUMask", "BYqTail", "BSpRough", ROW),
    "byw_support": ("BUCoeff", "BORepeat", "BYqBoth", "BSpRough", "BSpRed", "CountPrime"),
    "BYwRed": ("Smaller", STATE+"rpow_at", COUNT, SUM, MUL),
    "byw_fixed": ("BSpRed", "BYwRed", "BUCoeff", "BORepeat", "BUMask", "CountPrime", SUM),
    "BYwAll": ("BYqBoth", "BSpRough", COUNT, ROW),
    "BYwCross": ("BClLoss", "Smaller", "Within", MUL, SUM),
    "BYwCore": ("BUMask", "BORepeat", "BUCoeff", "BYqTail", "BYqBoth", "BYwAll",
                "BXqSupply", "BYwRed", "BSpRed", "BSpRough", "BOFades", "BYwCross", "BYqPay"),
    "byw_direct": ("BYwCore",),
    "BYwFace": ("BQtFace", "BCuCorners", "BXqGrid", "CountDvd", "BYwRed", "BSpRed", "BYqBoth",
                "BSpRough", "BORepeat", "BUCoeff", STATE+"rpow_at"),
    "byw_face": ("BYwCore", "BUIndependent", "BYwAll", "BYwFace", "BORepeat", "BUCoeff"),
    "byw_extract": ("BUIndependent", "BYwAll", "BYwFace"),
    "BYwJoint": ("BYwFace", "BUIndependent", "BYwAll", "BUCoeff", "BORepeat", "BEAfter", "BOFades", "BYqBoth", "BSpRough"),
    "BYwResult": ("BYvResult", "BYwCore", "BYwJoint"),
    "byw_return": ("BYwResult",),
    "byw_model": ("BYwResult",),
}
INDEPENDENT = {
    "byw_direct": ("BUBSD", "BUIndependent", "BUAdvance", "BYwJoint", "BYwFace", "BYvJoint"),
    "byw_tail": ("BUIndependent", "BUAdvance", "BOFades", "BOThin", "BYqBoth", "BYwCross"),
    "byw_average": ("BUCoeff", "BORepeat", "BOFades", "BUIndependent"),
    "byw_rough_loss": ("BUIndependent", "BOFades", "BUCoeff", "byw_tail"),
    "byw_support": ("BUIndependent", "BOFades", "BOThin", "byw_face"),
    "byw_fixed": ("BUIndependent", "BOFades", "BOThin", "byw_face", "bxq_link", "BVOutside"),
    "byw_all": ("BUIndependent", "BOFades", "BOThin", "byw_face", "bxq_link", "BVOutside"),
    "byw_extract": ("BOFades", "BOThin", "byw_core", "byw_face", "byu_supply"),
    "byw_joint": ("BUBSD", "BUClaim", "BUStep"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed square descent reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed square descent files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byw_core without the byw_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed square descent kernel")
    rows, proofs, *_ = json.loads(raw)
    # Retain the predecessor's proof content and replace its three wrappers.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL, supplier.CORE_ENTRY}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    # Each pinned JSON tree is acyclic and remains live until the nested
    # comparisons return. Avoid repeatedly tracing all previous trees.
    enabled = gc.isenabled()
    try:
        gc.disable()
        supplier.check_predecessors(pinned, statements)
    finally:
        if enabled:
            gc.enable()


if __name__ == "__main__":
    points.main(BRANCH)
