"""Audit lower bounds for cancellation on the original layers.

--build [BUlModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prime-positions"))
import check_prime_positions as supplier
from check_prime_positions import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-uniform-loss"
PREFIX = "BUl"
ENTRY, MODEL, RESULT = (NS + n for n in ("bul_return", "bul_model", "BUlResult"))
LEDGER_KEY = "positions_summary_sha256"
BSD_LEDGER = "29b4eb02e2d6dd4d078b620b320f32b101db0a798cfebc2f15db3af6d90bf5ff"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bul_unique": ("cd_antisymm", "cd_move"),
    "bul_factor": ("count_euclid", "bp_odd_one"),
    "bul_join": ("crt_product_dvd", "cd_trans"),
    "bul_tally": ("tally_product", "tally_start"),
    "bul_digit": ("bul_tally", "multiplicity_power", "multiplicity_power_test", "tally_exists"),
    "bul_double": ("be_column_pair", "bu_data", "bu_law", "bu_start"),
    "bul_triple": ("bpy_full", "bpo_positive", "bo_layer"),
    "bul_two": ("bul_digit", "bul_double", "bu_reading"),
    "bul_three": ("bul_digit", "bul_triple", "bo_layer"),
    "bul_image": ("bul_factor", "bul_join", "bx_block_exists", "bx_block_info", "row_count_descent"),
    "bul_pack": ("bul_image", "bul_unique", "bmag_pack", "bmag_lower", "bsp_rough_data", "bmo_mono"),
    "bul_layer": ("bo_begin", "bo_layer", "bo_layers", "bu_reading", "bul_two", "bul_three"),
    "bul_mass": ("bcn_range", "biv_seen", "bsz_flat_mono", "bo_sum_data"),
    "bul_rate": ("bcl_exact", "bul_mass", "bng_rough", "bng_rate", "bo_layer"),
    "bul_at": ("bmo_pow", "cd_mul"),
    "bul_mono": ("bmo_mul", "bds_harmonic_add", "bmo_mono"),
    "bul_bound": ("bk_unit", "bo_layer", "bsp_factor", "bul_layer", "bul_pack", "bul_rate"),
    "bul_down": ("bo_supply", "bo_layer", "bo_layers", "bsp_join", "bul_sign", "cd_trans"),
    "bul_band": ("bcl_exact", "bul_down", "bul_layer", "bul_at", "bul_mono", "bul_bound", "divisor_within"),
    "bul_thin": ("bmd_negative", "bul_band"),
    "bul_axis": ("bk_unit", "bo_supply", "bpy_select", "bul_band"),
    "bul_common": ("bo_replace", "bu_reading", "bul_thin", "bul_axis"),
    "bul_face": ("bul_common",),
    "bul_square": ("bng_ladder", "bsp_factor", "bx_block_info", "row_count_descent"),
    "bul_large": ("bul_mass", "bul_square", "bmag_pack", "bmd_slice_scan"),
    "bul_test": ("bcl_exact", "bng_cut", "bul_sign", "bul_large", "bul_band"),
    "bul_result": ("bqt_result", "bqt_pair", "bul_face", "bul_test", "bul_common", "bul_width",
                   "bul_layer", "bul_band", "bul_image", "bul_unique", "bul_pack"),
    "bul_return": ("polar_select", "bul_result", "bqt_result"),
    "bul_model": ("bul_return", "polar_closed", "polar_recover"),
}
RECORD = ("BUlResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
STATEMENTS = {
    "BUlRoot": ("CountDvd", COUNT, ROW, POWER),
    "bul_unique": ("BUlRoot", ROW),
    "bul_digit": ("CountPrime", "Smaller", "Within", "BUlRoot", POWER, MUL, SUM),
    "BUlSlots": ("CountPrime", "CountDvd", "BUlRoot", POWER, ROW),
    "bul_double": ("BUCoeff", "BUMask", "CountPrime", "CountDvd", POWER, MUL, ROW),
    "bul_triple": ("BUCoeff", "BUMask", "BORepeat", "CountPrime", "CountDvd", POWER, MUL, ROW),
    "bul_image": ("BBFactors", "BOData", "BSpAvoid", "BUlRoot", "BUlSlots", ROW),
    "bul_pack": ("BBFactors", "BOData", "BOScan", "BSmSize", "BSpRough", "BUlSlots", "Within", POWER),
    "BUlWidth": (ROW, SUM),
    "bul_layer": ("BORepeat", "BUCoeff", "BUMask", "BUlSlots", "BUlWidth", ROW),
    "bul_down": ("BOData", "BORepeat", "CountDvd", "Smaller", "Within"),
    "bul_mass": ("BOData", "BOScan", "BOTotal", "BSmSize", "Within", SUM, MUL),
    "bul_rate": ("BClLoss", "BORepeat", "BOScan", "BSmSize", "BSpRough", "BUCoeff",
                 "BUMask", "Smaller", "Within", SUM, MUL),
    "BUlAt": (SUM, MUL, POWER),
    "bul_mono": ("BUlAt", "Within"),
    "bul_bound": ("BClLoss", "BORepeat", "BUCoeff", "BUMask", "BUlAt", "BUlWidth", "Smaller", "Within"),
    "BUlBand": ("BClLoss", "BORepeat", "BUCoeff", "BUlAt", "BUlWidth", "CountDvd", "Smaller", "Within"),
    "bul_band": ("BORepeat", "BUCoeff", "BUMask", "BUlBand", "Smaller"),
    "bul_thin": ("BORepeat", "BOThin", "BUCoeff", "BUMask", "BUlBand", "BVOutside", "CountPrime", POWER),
    "bul_axis": ("BORepeat", "BUCoeff", "BUMask", "BUlBand", "BVOutside", "CountPrime", MUL),
    "BUlCommon": ("BOFades", "BORepeat", "BUCoeff", "BUlBand", "CountDvd", "CountPrime", POWER, MUL),
    "bul_face": ("BCuCorners", "BORepeat", "BQtFace", "BQtPair", "BUCoeff", "BUSpan", "BUlCommon", "BVInsert"),
    "bul_square": ("BSpAvoid", "BUCoeff", "BUMask", "Within", MUL),
    "bul_large": ("BOScan", "BOTotal", "BSmSize", "BUCoeff", "BUMask", "Within", MUL, SUM),
    "BUlTest": ("BClLoss", "BUCoeff", "BUlBand", "Smaller", "Within", SUM, MUL, ROW),
    "BUlResult": ("BQtResult", "BORepeat", "BUCoeff", "BUMask", "BUFree", "BUPoint", "BVPick",
                  "BUlBand", "BUlCommon", "BUlTest", "BUlWidth", "BUlRoot", "BQtFace", "BSpRough", "BOScan"),
    "bul_return": RECORD,
    "bul_model": RECORD,
}
NO_CLAIM = ("BUClaim", "BUBSD", "BUIndependent")
NEITHER = NO_CLAIM + ("BUFree", "BOThin", "BOFades")
INDEPENDENT = {
    **{n: NEITHER for n in (
        "BUlRoot", "bul_unique", "bul_tally", "bul_digit", "bul_double", "bul_triple",
        "BUlSlots", "bul_image", "bul_pack", "bul_layer", "bul_down", "bul_mass", "bul_rate",
        "BUlAt", "bul_mono", "bul_bound", "BUlBand", "bul_band", "bul_axis", "bul_square",
        "bul_large", "BUlTest", "bul_test")},
    # The inherited bmd_negative proof uses BOFades through its suppliers.
    "bul_thin": NO_CLAIM + ("BUFree",),
    "bul_common": NO_CLAIM + ("BUFree",),
    "bul_face": NO_CLAIM,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed positions reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed positions files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bul_return", "bul_model")}
DIRECT["bul_return"] = ("polar_select", "bul_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bul_result without the bul_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed positions kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bqt_result directly. Compare every inherited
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
