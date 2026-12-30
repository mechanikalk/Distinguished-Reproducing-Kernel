"""Check the signed descent on bounded intervals.

--build [BYvModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-signed-window"))
import check_signed_window as supplier
from check_signed_window import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-square-descent"
PREFIX = "BYv"
ENTRY, MODEL, RESULT = (NS + n for n in ("byv_return", "byv_model", "BYvResult"))
CORE_ENTRY = NS + "byv_direct"
LEDGER_KEY = "signed_window_summary_sha256"
BSD_LEDGER = "693739066ea54ff521c21318f9bce8d8b85037f01a7ca09b628bcbc092fae59c"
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
    "byv_block_step": ("be_order", STATE+"am_compose", "bds_harmonic_add"),
    "byv_blocks": ("byv_block_step", "bds_harmonic_block", "bk_next", "bp_grid"),
    "byv_read": ("bcn_mass_cover", "brv_mean_cover", "bds_stride", "biv_seen"),
    "byv_room": ("byv_blocks", "biv_seen", "read_no_back", "bp_grid"),
    "byv_search": ("bex_charge", "bds_bound", "bp_grid", "bo_next"),
    "byv_compare": ("bmo_loss_cancel", "be_neg", "be_mono"),
    "byv_control": ("be_drop", "bk_empty", "bcn_whole", "be_neg"),
    "byv_seek": ("byv_search", "byv_control", "byv_compare", "bds_harmonic_block"),
    "byv_cross": (STATE+"rc_distance", "bk_next", "be_neg", "bmo_loss_cancel"),
    "byv_span": ("biv_earlier", "bhs_area", "byv_seek", "byv_cross", "bcn_mass_read"),
    "byv_hit": ("byv_span", "byv_read", "byv_room"),
    "byv_runs": ("byv_hit", "bwn_root", "bb_middle_half"),
    "byv_three": ("bin_data", "bin_add_total", "bq_box_diff", "bb_middle_half"),
    "byv_align": ("count_remainder", "bds_harmonic_add"),
    "byv_common": ("byv_runs", "byv_three", "byv_align"),
    "byv_core": ("bu_reading", "bo_replace", "bo_more", "bcv_first", "bdv_local", "byv_common"),
    "byv_direct": ("polar_select", "byv_core", MEMBER),
    "byv_grid": ("count_common_multiple", "divisor_within", "count_square_bound"),
    "byv_extract": ("byu_extract",),
    "byv_face": ("bu_advance", "bu_interval", "bv_pick", "bqt_pair", "byu_supply", "be_after",
                 "byv_grid", "bv_join", "byu_hit", "bxq_link"),
    "byv_joint": ("byv_face", "byv_extract"),
    "byv_return": ("byv_direct", "byv_joint", "byu_core", "byu_joint", "byu_face", "byu_rank", MEMBER),
}
ROUTES = {
    "byv_direct": ("polar_select", "bo_replace", "bu_reading", "bcv_first", "bdv_local",
                   "byv_common", "byv_span", "byv_cross", "byv_runs", "byv_three", "byv_align",
                   "bhs_area", "byv_room", "bex_charge", "bin_add_total", "BOFades", "BUCoeff"),
    "byv_joint": ("byv_grid", "BPyStep", "bqt_pair", "byu_supply", "byu_hit", "byu_extract"),
    "byv_return": ("byv_direct", "byv_joint", "byu_rank", "BUClaim", "BUBSD", "bu_step"),
    "byv_model": ("byv_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYvAbove": ("BOTotal", "Smaller", "Within", SUM, MUL, COUNT),
    "byv_search": ("BYvAbove", "BOScan", "BCnPart", "Within"),
    "byv_seek": ("BYvAbove", "BHsArea", "BCnPart", "Smaller", "BOScan"),
    "byv_cross": ("BYvAbove", "BOTotal", "BOScan", "Within", "Smaller", "Box"),
    "byv_span": ("BCrSmall", "BOThin", "BODiv", "BCnCovers", "BOScan", "BOTotal", "Box"),
    "byv_hit": ("BCrSmall", "BOThin", "BODiv", "Smaller", "Within", "BOTotal", "Box"),
    "byv_runs": ("BCrSmall", "BOThin", "BWnFlat", "BWnRoot", "BOTotal", "Box"),
    "BYvThree": ("BOTotal", "BInPass", "BODiv", "BEBox", SUM),
    "BYvReturnRun": ("BYvThree", "CountDvd", "BWnRoot", "Within", "Smaller", MUL, SUM),
    "BYvCore": ("BUMask", "BORepeat", "BUCoeff", "BOFades", "BYvReturnRun", SUM, ROW),
    "byv_direct": ("BYvCore",),
    "BYvGrid": ("CountDvd", "BYvThree", "Within", "Smaller", MUL, SUM),
    "BYvFace": ("BYuHit", "BQtFace", "BYvGrid", "CountDvd", STATE+"rpow_at"),
    "byv_extract": ("BYvFace", "BUIndependent"),
    "byv_face": ("BOFades", "BUIndependent", "BUCoeff", "BORepeat", "BYvFace", "BYvCore"),
    "BYvJoint": ("BORepeat", "BUCoeff", "BOFades", "BUIndependent", "BYvFace", SUM),
    "BYvResult": ("BYuResult", "BYvCore", "BYvJoint"),
    "byv_return": ("BYvResult",),
    "byv_model": ("BYvResult",),
}
INDEPENDENT = {
    "byv_direct": ("BUIndependent", "BUAdvance", "BUBSD", "BYuMeet", "BYvFace", "BYvJoint", "BYuRank"),
    "byv_span": ("BUCoeff", "BUIndependent", "BExRecur", "bcr_cross", "bhs_prefix", "BWnFlat"),
    "byv_align": ("BUCoeff", "BOThin", "BOFades", "BUIndependent"),
    "byv_extract": ("BOFades", "byv_core", "byv_face"),
    "byv_face": ("BUBSD", "BUClaim", "BUStep"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed signed window reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed signed window files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byv_core without the byv_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed signed window kernel")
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
