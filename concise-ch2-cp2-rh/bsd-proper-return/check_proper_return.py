"""Audit proper divisor totals and the prime-cube readings.

--build [BVuModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-depth-return"))
import check_depth_return as supplier
from check_depth_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-proper-return"
PREFIX = "BVu"
ENTRY, MODEL, RESULT = (NS + n for n in ("bvu_return", "bvu_model", "BVuResult"))
CORE_ENTRY = NS + "bvu_direct"
LEDGER_KEY = "depth_return_summary_sha256"
BSD_LEDGER = "cbeec2b7875f828a05d7919894871bad85f4dbeee8ccf92910b4efcf7c499e7e"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "bvu_cross": ("bdv_signed", "be_plus", "bex_signed", "bpg_total_add"),
    "bvu_small": ("bpg_scan_add", "be_plus", "bb_middle_half"),
    "bvu_read": ("bvu_small", "bvu_cross", "bcr_down", "bex_back", "bcr_start", "bex_recur"),
    "bvu_zero": ("bpg_total_add",),
    "bvu_split": ("bvu_step", "bvu_start", "bge_sub", "bvu_zero", "bpg_div_add"),
    "bvu_down": ("bvu_step", "bge_sub", "bvu_zero"),
    "bvu_fade": ("bvu_down", "bvu_start"),
    "bvu_sub": ("bvu_split", "bge_sub", "bpg_div_add", "bp_grid", "bin_thin", "bvu_step"),
    "bvu_full": ("bpg_div_add", "bin_add"),
    "bvu_layers": ("bvu_sub", "bvu_full", "bvu_fade", "bsp_split", "bdv_local", "bdv_flat"),
    "bvu_keep": ("bin_pass_add", "bin_full", "bin_add"),
    "bvu_last": ("bvu_keep",),
    "bvu_first": ("bin_at", "bin_before"),
    "bvu_slope": ("bvu_last", "bpg_div_add", "bin_add"),
    "bvu_insert": ("bin_powers", "bin_insert"),
    "bvu_jump": ("bvu_slope", "bvu_insert", "bin_jump_iff", "bsz_square", "bu_reading"),
    "bvu_negative": ("bdv_negative", "bin_prefix", "bds_bound"),
    "bvu_weight": ("bsz_scan_zero", "bsz_div_scan", "bsz_pos", "bsz_blank", "bin_threshold"),
    "bvu_excess": ("bvu_negative", "bvu_weight", "bsz_totals"),
    "bvu_growth": ("bvu_read", "bvu_layers", "bwn_runs", "bvu_first", "bvu_excess", "bin_threshold"),
    "bvu_core": ("bvu_jump", "bvu_growth", "bsz_last", "bvu_last"),
    "bvu_direct": ("polar_select", "bvu_core"),
    "bvu_list": ("bu_mask", "bcu_output", "bsz_grid"),
    "bvu_single": ("bpt_single", "bvu_list", "bv_join", "bv_map"),
    "bvu_joint": ("bin_supply", "bu_mask", "bv_pick", "bcu_count", "bvu_list", "bvu_single"),
    "bvu_return": ("bvu_direct", "bvu_joint", "bdv_core", "bdv_drop", "bkr_bounds", "bkr_across",
                   "bkr_identity", "bkr_only", "bkr_result", "bcd_result", "bcd_drift", "bwy_result",
                   "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result"),
}
ROUTES = {
    **DIRECT,
    "bvu_direct": ("polar_select", "bvu_jump", "bvu_excess", "bvu_sub", "bvu_growth",
                   "bex_back", "bex_follow", "bcr_cross", "bwn_runs", "bsz_last"),
    "bvu_return": (*DIRECT["bvu_return"], "bvu_growth", "bsz_grid", "bvu_insert", "bvu_slope"),
    "bvu_model": ("bvu_return", "polar_closed", "polar_recover"),
}
BOTH = ("BORepeat", "BInStack", "BOFades", "BUCoeff", "Within", SUM)
STATEMENTS = {
    "BVuBack": ("BGeAdd", "BOThin", "BODiv", "BOData"),
    "bvu_read": ("BVuBack", "BCrSmall", "BExRecur"),
    "bvu_sub": ("BVuBack", "BGeAdd"),
    "bvu_layers": BOTH + ("BVuBack", "BWnFlat"),
    "BVuJump": ("BInJump", MUL, SUM),
    "bvu_jump": ("BVuJump", "BInStack", "BORepeat", "BUCoeff"),
    "bvu_keep": ("BInLast", "BODiv"),
    "bvu_slope": ("BInLast", "BInPass", "BORepeat", MUL, SUM),
    "BVuExcess": ("BOTotal", "BSzKeep", "BSzRest", "BInStack", "Smaller", SUM),
    "BVuRuns": ("BWnRoot", "Smaller", "Within", "BOTotal", "Box", MUL, SUM),
    "bvu_growth": BOTH + ("BVuRuns", "BVuExcess", "Smaller"),
    "BVuRows": ("BVuJump", "BOFades", "BVuRuns", "BVuExcess", "BORepeat", "BSzStop", "BInLast"),
    "BVuCore": ("BUMask", "BUCoeff", "BInStack", "BVuRows"),
    "bvu_direct": ("BVuCore",),
    "BVuTest": ("BSzGrid", "BVuJump", "BPtMarks", "BInGrid", "BPtSeen", "BInStack", "BORepeat", "BCuList"),
    "bvu_single": ("BVuTest", "BUIndependent", "BVuRows", "BInStack", "BORepeat"),
    "BVuJoint": ("BVuTest", "BUIndependent", "BVuRows", "BVuJump", "BSzGrid", "BUChain", "BCuList", "BCuCorners", "BVPick"),
    "BVuResult": ("BDvResult", "BVuCore", "BVuJoint"),
    "bvu_return": ("BVuResult",),
    "bvu_model": ("BVuResult",),
}
NO_RANK = ("BUBSD", "BUClaim", "BUIndependent", "BUFree", "BUChain", "BWsRun", "BHwCut", "BHwLoss")
NO_EARLIER = NO_RANK + ("brv_proper", "brv_negative", "bin_fade_shift", "bin_fade", "bdv_layers")
INDEPENDENT = {
    "bvu_jump": NO_RANK + ("BOFades", "BOThin", "BExRecur"),
    "bvu_sub": NO_RANK + ("BUCoeff", "BUMask", "BExRecur", "BCrSmall"),
    "bvu_layers": NO_EARLIER,
    "bvu_weight": NO_RANK + ("BOFades", "BOThin", "BUCoeff"),
    "bvu_excess": NO_EARLIER + ("BUCoeff",),
    "bvu_growth": NO_EARLIER,
    "BVuTest": NO_RANK + ("BOFades", "BVuRows", "BCuCorners", "BVPick"),
    "bvu_direct": NO_EARLIER,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed depth_return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed depth_return files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bvu_core without the bvu_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed depth_return kernel")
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
