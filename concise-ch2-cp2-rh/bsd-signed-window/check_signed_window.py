"""Check the signed totals on multiplicative intervals.

--build [BYuModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-paired-loss"))
import check_paired_loss as supplier
from check_paired_loss import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-signed-window"
PREFIX = "BYu"
ENTRY, MODEL, RESULT = (NS + n for n in ("byu_return", "byu_model", "BYuResult"))
CORE_ENTRY = NS + "byu_direct"
LEDGER_KEY = "paired_loss_summary_sha256"
BSD_LEDGER = "fa5f540a48aeca664b17347b36473e8e13a4ef1b6710d6d34b091b037cb0f987"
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
    "byu_stride": ("be_stride", "be_order", "be_skip", "bds_harmonic_add"),
    "byu_filter": ("byu_stride", "be_factor", "bk_stride", "be_diff", "be_add"),
    "byu_agree": ("be_finite_compare", "bu_count", "bo_layers", "bo_total_iff"),
    "byu_compose": ("bhc_assoc",),
    "byu_finite": ("be_walk", "be_column", "byu_agree", "byu_compose", "byu_filter"),
    "byu_cost": ("bhc_assoc", STATE+"ag_distrib", STATE+"ad_right"),
    "byu_find": ("bds_bound", "bhw_box", "bo_sum_data", "bqh_back"),
    "byu_ladder": ("be_column_pair", "bng_next", "bu_start"),
    "byu_square": ("bsp_factor", "bx_block_exists", "byu_ladder"),
    "byu_large": ("bmd_slice_scan", "byu_square", "ba_triangle_scan", "bul_mass"),
    "byu_last": ("bo_cases", "cd_self"),
    "byu_prefix": ("byu_last", "bmag_size_data"),
    "byu_lower": ("byu_large", "byu_prefix", "bxz_scan"),
    "byu_locate": ("bnp_power_pick", "bsp_factor_base", "bu_omit", "ba_filter"),
    "byu_force": ("bng_cut", "byu_lower", "byu_cost", "byu_locate", "be_read"),
    "byu_choice": ("byu_find", "byu_force", "bo_layer", "bhc_assoc"),
    "byu_core": ("bu_mask", "byu_finite", "byu_choice"),
    "byu_direct": ("polar_select", "byu_core", MEMBER),
    "byu_mass_mono": ("bsz_flat_mono", "bsz_div_scan"),
    "byu_loss_mono": ("byu_mass_mono", "bng_lesser", "bds_harmonic_add"),
    "byu_interval": ("bfr_pair", "bfr_prime", "bmd_uniform", "bng_rough", "bcl_floor",
                     "bcl_ceiling", "byu_mass_mono", "byu_loss_mono"),
    "byu_hit": ("byq_core", "blj_first", "blj_conflict", "byu_interval"),
    "byu_joint": ("bv_join", "bxq_link", "byu_hit", "be_read"),
    "byu_face": ("bu_advance", "bu_interval", "bv_pick", "bqt_pair", "bu_reading", "bv_join"),
    "byu_extract": ("bt_pick", "bv_forget", "bmo_live"),
    "byu_meet": ("byu_extract", "bu_advance", "bqt_pair", "bxq_link", "bv_join", "byu_hit"),
    "byu_supply": ("be_read", "within_trans", "cd_mul"),
    "byu_rank": ("byu_supply", "byu_meet"),
    "byu_return": ("byu_direct", "byt_core", "byt_joint", "byu_joint", "byu_face", "byu_rank", MEMBER),
}
ROUTES = {
    "byu_direct": ("polar_select", "byu_find", "byu_ladder", "byu_prefix", "byu_locate",
                   "byu_stride", "byu_finite", "BUCoeff", "BOTotal"),
    "byu_return": ("byu_direct", "byu_interval", "byu_face", "byu_joint", "byu_hit",
                   "bqt_pair", "bu_reading", "bu_step", "byt_joint"),
    "byu_model": ("byu_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYuWindow": ("Within", "BEBox", "BOTotal", COUNT, ROW),
    "BYuMove": ("BORepeat", "BUCoeff", "BYuWindow", MUL),
    "byu_finite": ("BYuMove", MUL),
    "byu_find": ("BYuWindow", "BOTotal", "Box", MUL, "Within"),
    "byu_prefix": ("BORepeat", "BSmSize", "Within"),
    "byu_cost": (SUM, MUL, COUNT, ROW),
    "byu_lower": ("BUCoeff", "BORepeat", "BOTotal", "Within"),
    "byu_locate": ("BUCoeff", "Smaller", "CountDvd", "CountPrime", STATE+"rpow_at"),
    "BYuPower": ("BUCoeff", "Smaller", "CountPrime", STATE+"rpow_at", "Within", "CountDvd"),
    "byu_force": ("BYuPower", "BORepeat", "BUCoeff", "BOTotal", "BEBox"),
    "BYuChoice": ("BYuPower", "BORepeat", "BUCoeff", "BOTotal", "Box", SUM, MUL, "Within"),
    "BYuCore": ("BUMask", "BYuChoice", COUNT, ROW),
    "BYuOften": ("BClLoss", "Within", MUL),
    "byu_interval": ("BUCoeff", "BORepeat", "Smaller", "CountPrime", "BYuOften"),
    "BYuHit": ("BYuPower", "BXqGrid", "BLjPair", "BYqBoth", "BXqFirst", "BYuOften", "BUCoeff"),
    "BYuRun": ("BYuHit", "BYuChoice", "BYuWindow", "BUCoeff", "BORepeat"),
    "BYuJoint": ("BVOutside", "BUMask", "BYuRun"),
    "BYuInsert": ("BCuCorners", "BQtFace", "BUCoeff", "BYuRun", "BOAgree", "BOTotal", "BODiv", "BVOutside"),
    "BYuFace": ("BUMask", "BUFree", "BVPick", "BUPoint", "BUIndependent", "BYuInsert"),
    "BYuMeet": ("BQtFace", "BUCoeff", "BORepeat", "BYuHit", STATE+"rpow_at", "CountDvd"),
    "byu_extract": ("BQtFace", "BUIndependent"),
    "byu_meet": ("BYuMeet", "BUIndependent", "BXqSupply", "BUCoeff"),
    "byu_supply": ("BYuCore", "BORepeat", "BEAfter", "BXqSupply", "BUCoeff"),
    "BYuRank": ("BYuMeet", "BUIndependent", "BXqSupply", "BUCoeff", "BORepeat", "BEAfter"),
    "BYuResult": ("BYtResult", "BYuCore", "BYuJoint", "BYuFace", "BYuRank"),
    "byu_direct": ("BYuCore",),
    "byu_return": ("BYuResult",),
    "byu_model": ("BYuResult",),
}
INDEPENDENT = {
    "byu_direct": ("BUIndependent", "BUFree", "BUAdvance", "BOFades", "BOThin", "BUBSD",
                   "BUChain", "BVPick", "BYsCut", "BYtSmall", "BYtTogether", "BYuOften"),
    "byu_find": ("BUCoeff", "BOThin", "BOFades", "BYuPower", "BUIndependent"),
    "byu_lower": ("BOThin", "BUIndependent", "BOFades", "BYuChoice"),
    "byu_joint": ("BUIndependent", "BUFree", "BOFades", "BUClaim", "BUBSD", "BVPick"),
    "byu_supply": ("BOFades", "BOThin", "BUIndependent", "BUAdvance", "BUBSD"),
    "byu_rank": ("BOFades", "BUClaim", "BUBSD", "byu_return"),
    "byu_face": ("BOFades", "BOThin", "BUClaim", "BUBSD", "byu_return"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed paired loss reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed paired loss files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byu_core without the byu_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed paired loss kernel")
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
