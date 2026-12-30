"""Audit the growth at distinct depths.

--build [BMcModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prefix-descent"))
import check_prefix_descent as supplier
from check_prefix_descent import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-depth-excess"
PREFIX = "BMc"
ENTRY, MODEL, RESULT = (NS + n for n in ("bmc_return", "bmc_model", "BMcResult"))
LEDGER_KEY = "prefix_descent_summary_sha256"
BSD_LEDGER = "18435e1474c2310dff5d34f4988a92c7475e554fdfd3682a6d68e76c3344336c"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bmc_size": ("bo_prime", "bpy_column", "bpy_full", "bu_mask"),
    "bmc_gain_step": ("be_skip", "bds_harmonic_add"),
    "bmc_gain_square": ("bp_square_gap", "be_both"),
    "bmc_gain": ("bmc_gain_step", "bmc_gain_square"),
    "bmc_column": ("bmc_size", "bmc_gain"),
    "bmc_extend": ("bop_density", "count_euclid"),
    "bmc_split": ("count_prime_induction", "bmc_extend"),
    "bmc_period": ("bcv_sparse", "bds_period"),
    "bmc_either": ("bo_prime", "bo_layer"),
    "bmc_choose": ("bmc_period", "bmc_either", "bmc_split", "bop_grid"),
    "bmc_slice_hit": ("bmd_slice_data", "bmd_slice_scan", "bmd_slice_pay", "bmag_pack"),
    "bmc_slice": ("bmc_slice_hit", "bmd_slice_split", "bfs_add"),
    "bmc_weigh": ("be_both", "be_mono"),
    "bmc_link": ("bmc_weigh", "bhc_assoc"),
    "bmc_lift": ("bmc_link", "be_order"),
    "bmc_fresh": ("bmc_slice", "bmd_ones_floor", "bmc_lift"),
    "bmc_base": ("bmd_down", "be_order"),
    "bmc_repeat": ("bsz_flat_mono", "be_both"),
    "bmc_induct": ("bmc_base", "bmc_repeat", "bmc_fresh", "count_prime_induction",
                   "bop_density", "bsp_factor"),
    "bmc_ready": ("bmc_column", "bmc_induct", "count_common_multiple"),
    "bmc_root": ("be_order", "be_mono"),
    "bmc_cover": ("bmc_root", "bmd_lower", "bmd_upper"),
    "bmc_start": ("bmag_first", "bmag_rule"),
    "bmc_upper": ("bk_next", "bo_prefix"),
    "bmc_step": ("bmc_upper", "bds_harmonic_block", "bmag_grow"),
    "bmc_witness": ("bmc_start", "bmc_step", "bmag_stop"),
    "bmc_loss": ("bcl_exact", "bcl_floor", "bpg_cancel"),
    "bmc_peaks": ("bmc_witness", "bmc_loss"),
    "bmc_pair": ("bmc_ready", "bmc_choose", "bmc_cover", "bmc_peaks"),
    "bmc_save": ("bng_rough", "bcl_exact", "be_both"),
    "bmc_cancel": ("bmc_pair", "bul_down", "bmc_save"),
    "bmc_mark": ("bmc_cancel", "bul_sign", "bng_square", "bds_bound"),
    "bmc_pick": ("bv_pick", "bsp_marked", "bv_forget", "bce_after", "bmc_mark"),
    "bmc_result": ("bpz_result", "bmc_pick", "bmc_pair", "bmc_cancel", "bfs_thin", "bmd_negative", "bul_axis"),
    "bmc_return": ("polar_select", "bmc_result"),
    "bmc_model": ("bmc_return", "polar_closed"),
}
RECORD = ("BMcResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
SCAN = ("BACovers", "BAOnes", "BNpPart", "BOScan", MUL)
PAIR = ("BORepeat", "BUCoeff", "BUMask", "Whole", ROW)
STATEMENTS = {
    "BMcColumn": ("BSmSize", "Within", MUL, SUM),
    "BMcCmp": ("Within", MUL),
    "BMcAt": SCAN + ("BSpRough", "BSmSize", "BMcCmp", SUM),
    "BMcReady": ("BMcAt", "BOScan", "BSpAvoid", "BSpRough", "BAOnes", "CountPrime", "CountDvd"),
    "BMcCover": SCAN + ("Within",),
    "BMcStage": SCAN + ("BMagLead", "Within"),
    "BMcPeaks": ("BClLoss", "Within", "Smaller", MUL, SUM),
    "BMcJoint": ("BMcPeaks", "CountDvd", "BSpRough"),
    "BMcCancel": ("BClLoss", "Within", MUL, COUNT),
    "bmc_size": PAIR + ("CountPrime", "BSmSize", "CountDvd", "Within", MUL),
    "bmc_slice": ("BBFactors", "BNpPart", "BOScan", "BSmSize", "BSpRough", "CountPrime", MUL),
    "bmc_choose": ("BORepeat", "BSpAvoid", "CountDvd", "CountPrime", "BOScan", ROW),
    "bmc_pair": PAIR + ("BMcJoint", COUNT),
    "bmc_cancel": PAIR + ("Smaller", "BMcCancel", COUNT),
    "BMcMark": ("BSpColumn", "BARead", "BMcCancel", "Within", "BORepeat", "BUCoeff", "Smaller", SUM),
    "bmc_pick": ("BORepeat", "BUCoeff", "BUMask", ROW, "BMcMark", "BVPick", "BVOutside", "BUIndependent"),
    "BMcResult": PAIR + ("BPzResult", "BMcJoint", "BMcCancel", "BOFades", "Smaller",
                         "BMcMark", "BVPick", "BVOutside", "BUIndependent"),
    "bmc_return": RECORD, "bmc_model": RECORD,
}
NO_CONCLUSION = ("BUBSD", "BUClaim", "BUStep", "BUIndependent", "BUAdvance",
                 "BUFree", "BUChain", "BVPick", "BOFades", "BOThin")
INDEPENDENT = {
    **{n: NO_CONCLUSION for n in ROUTES if n not in ("bmc_pick", "bmc_result", "bmc_return", "bmc_model")},
    "bmc_pick": ("BUBSD", "BUClaim", "BUStep", "BOFades", "BOThin"),
    **{n: NO_CONCLUSION + ("BUCoeff", "BORepeat") for n in
       ("BMcColumn", "BMcCmp", "BMcAt", "BMcReady", "BMcCover", "BMcStage",
        "BMcPeaks", "BMcJoint", "BMcCancel")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed prefix_descent reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed prefix_descent files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bmc_return", "bmc_model")}
DIRECT["bmc_return"] = ("polar_select", "bmc_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bmc_result without the bmc_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed prefix_descent kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bpz_result directly. Compare every inherited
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
