"""Check the signed prime losses on the original totals.

--build [BYtModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-tangent-drop"))
import check_tangent_drop as supplier
from check_tangent_drop import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-paired-loss"
PREFIX = "BYt"
ENTRY, MODEL, RESULT = (NS + n for n in ("byt_return", "byt_model", "BYtResult"))
CORE_ENTRY = NS + "byt_direct"
LEDGER_KEY = "tangent_drop_summary_sha256"
BSD_LEDGER = "085ade712e845eb32869c015ad08736857cff091cdca477d362644e9837c1f6b"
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
    "byt_lift": ("bds_harmonic_add", "bop_shrink", "bq_box_mul"),
    "byt_save_total": ("bpf_block", "bpf_save_prime", "bx_block_info", "byt_lift"),
    "byt_saving": ("bu_reading", "bcv_linear", "bsp_factor", "bwn_shift_saving", "byt_save_total"),
    "byt_term_pos": ("count_mul", STATE + "am_zero"),
    "byt_term": ("byt_term_pos", "bpf_hit", "bq_box_mul"),
    "byt_collect": ("byt_term", "bpf_allow", "ba_fold_column", "bmd_slice_scan"),
    "byt_average": ("bpf_average", "bpg_prefix", "bsz_div_scan"),
    "byt_double": ("bsz_flat_mono", "byj_uniform_scan", "bsz_div_scan"),
    "byt_fold": ("byt_saving", "byt_average", "bl_fold", "byt_double", "byt_collect", "bb_pad"),
    "byt_stride": ("ben_scan_bound", "be_self"),
    "byt_major": ("byt_stride", "ben_scan_bound", "be_neg", "bq_box_mul"),
    "byt_inside": ("bq_box_mul", "be_extent", "bk_upper"),
    "byt_together": ("bsm_size", "byt_major", "byj_transfer", "byj_compare", "byt_inside"),
    "byt_gap": ("byj_transfer", "byt_inside", "be_diff", "be_reduce"),
    "byt_small": ("bb_middle_after", "be_read", "byj_rest"),
    "byt_scan": ("byj_at_grid", "byj_area", "bq_grid"),
    "byt_cells": ("bor_signs", "byt_scan", "bv_map"),
    "byt_offset": (STATE + "ag_distrib", STATE + "rc_injective", STATE + "az_rotate", "bp_swap"),
    "byt_area": ("byt_offset", "bq_cell_unique", "bv_at_move"),
    "byt_position_bound": ("byt_area", "bp_grid"),
    "byt_position_same": ("byt_area", "bv_unique", "bpg_move"),
    "byt_position": ("byt_position_bound", "byt_position_same", "bpg_test"),
    "byt_separate": ("bv_separate", "byt_area", STATE + "ri_half_unique", STATE + "rc_injective"),
    "byt_pair": ("byt_cells", "byt_position", "byt_separate", "bv_join", "bv_keep"),
    "byt_core": ("byt_fold", "byt_pair"),
    "byt_direct": ("byt_core", "polar_select", MEMBER),
    "byt_joint": ("bo_more", "bo_replace", "bv_forget", "bys_all", "bu_replace", "byr_live",
                  "byr_chord", "byt_together", "byt_gap", "byt_small"),
    "byt_return": ("byt_direct", "bys_core", "bys_joint", "bys_together", "byt_joint", MEMBER),
}
ROUTES = {
    "byt_direct": ("polar_select", "BUCoeff", "byt_area", "byt_pair", "byt_saving",
                   "byt_collect", "byt_fold", "bpg_prefix", "bpf_average", "bwn_shift_saving"),
    "byt_return": ("byt_direct", "byt_joint", "byt_small", "byt_major", "byj_transfer",
                   "bys_drop", "bys_together", "byr_increment", "bu_step"),
    "byt_model": ("byt_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYtCell": ("BYoScan", "CountDivision", SUM, ROW),
    "byt_area": ("BYtCell", "BVAt", "Smaller", SUM),
    "BYtMark": ("BFsKeep", "BPgPrime", "BYtCell"),
    "BYtPair": ("BPgPrime", "BYtMark", "BYtCell", "BOData", "BYtWeight", ROW),
    "BYtWeight": ("BPgPrime", "Within", MUL, ROW),
    "byt_saving": ("BUCoeff", "BUMask", "BORepeat", "BSmSize", "BODiv", "BPgUnit", SUM, MUL),
    "byt_collect": ("BYtWeight", "BODiv", "BPgUnit", "BBFold", "Within", MUL),
    "BYtBound": ("BOData", "BYtWeight", "BOScan", "BLAt", "BSmSize", "BEBox"),
    "byt_fold": ("BUCoeff", "BORepeat", "BPgUnit", "BYtBound", "BSmSize"),
    "BYtCore": ("BUCoeff", "BUMask", "BORepeat", "BPgUnit", "BYtBound", "BYtPair", "BVFresh", "BUPoint"),
    "BYtTogether": ("BYtWeight", "BOTotal", "BODiv", "BYjRest", "BLAt", "BSmSize", "Box", "BEBox", SUM, MUL),
    "BYtGap": ("BOData", "BYtWeight", "BYjRest", "BLAt", "BEBox", SUM),
    "BYtSmall": ("BOScan", "BLAt", "BYjRest", "BEBox"),
    "byt_small": ("BOThin", "BODiv", "BYtTogether", "BYtSmall", "BYtWeight"),
    "BYtJoint": ("BUCoeff", "BUMask", "BORepeat", "BVPick", "BUFree", "BYsCut", "BOFades",
                 "BYtPair", "BYtMark", "BYtTogether", "BYtGap", "BYtSmall", "BUSpan", "BVInsert", SUM),
    "BYtResult": ("BYsResult", "BYtCore", "BYtJoint"),
    "byt_direct": ("BYtCore",),
    "byt_return": ("BYtResult",),
    "byt_model": ("BYtResult",),
}
INDEPENDENT = {
    "byt_direct": ("BUIndependent", "BUFree", "BUAdvance", "BOFades", "BOThin", "BUBSD",
                   "BUChain", "BVPick", "BYsCut", "BYtSmall", "BYtTogether"),
    "byt_pair": ("BUCoeff", "BUFree", "BOThin", "BOFades", "BVPick", "BYsCut"),
    "byt_fold": ("BUFree", "BOThin", "BOFades", "BYtCell", "BYtPair"),
    "byt_together": ("BUIndependent", "BUFree", "BOThin", "BOFades", "BUCoeff"),
    "byt_gap": ("BUIndependent", "BUFree", "BOThin", "BOFades", "BUCoeff"),
    "byt_joint": ("BUIndependent", "BUClaim", "BUBSD", "byt_direct", "byt_return"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed tangent drop reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed tangent drop files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byt_core without the byt_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed tangent drop kernel")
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
