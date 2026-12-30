"""Audit prime positions after a free insertion.

--build [BQtModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prime-recovery"))
import check_prime_recovery as supplier
from check_prime_recovery import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prime-positions"
PREFIX = "BQt"
ENTRY, MODEL, RESULT = (NS + n for n in ("bqt_return", "bqt_model", "BQtResult"))
LEDGER_KEY = "recovery_summary_sha256"
BSD_LEDGER = "ccb3ec8936036a2764c6a476af12fa134d46daa2d9a0c0f5ca29142faac640e0"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bqt_split": ("count_read_next", "count_read_start", "bp_swap"),
    "bqt_cells": ("bqt_split", "ba_single", "bv_scan"),
    "bqt_unmarked": ("bv_cell_move",),
    "bqt_exchange": ("bcu_exchange", "bcu_inside", "bcu_move", "bu_nested", "bu_replace"),
    "bqt_decide": ("blf_mark", "bv_cell_move", "bv_cell_same", "bv_join", "bv_seen"),
    "bqt_jump": ("bsp_marked", "ba_take", "bgd_jump", "bo_prime_step", "bq_grid", "bv_cut", "bv_hit"),
    "bqt_face": ("bcu_loss_count", "bcu_balance", "bic_balance", "bqt_cells", "bqt_decide",
                 "bqt_exchange", "bqt_jump", "bqt_unmarked", "bv_forget", "bv_join"),
    "bqt_columns": ("blf_read", "bqt_fresh", "bsp_marked", "bv_cell_move", "bv_insert", "bv_join"),
    "bqt_window": ("bb_middle_after", "bsim_window", "bv_join"),
    "bqt_move": ("bam_cell", "bhc_signed", "blf_mark", "bor_loss", "bp_odd_one", "bv_null_diff"),
    "bqt_room": ("bsim_supply", "bpt_pair", "bqt_window", "bqt_move", "bqt_columns", "bv_join",
                 "bb_middle_after", "divisor_within"),
    "bqt_next": ("bk_next", "bo_sum_data", "bor_balance", "defect_assoc"),
    "bqt_resolve": ("bp_swap", "defect_assoc"),
    "bqt_mix": ("be_mono", "bk_at_data", "bk_next", "bor_balance", "bqt_next", "bqt_resolve"),
    "bqt_same": ("bk_at_data",),
    "bqt_error": ("bcv_linear", "bds_harmonic_add", "be_mono", "bhc_assoc", "bq_box_mul"),
    "bqt_compare": ("be_add", "be_diff", "be_drop", "be_read", "be_reduce", "be_times", "packet_commute"),
    "bqt_accuracy": ("bo_layer", "bqt_mix", "bqt_same", "bqt_error", "bqt_compare", "be_times", "be_more"),
    "bqt_pair": ("bcu_count", "bcu_double", "bo_more", "bqt_face", "bqt_room", "bqt_accuracy"),
    "bqt_result": ("bjt_result", "bqt_accuracy", "bqt_pair", "bu_advance", "bu_interval", "bv_pick"),
    "bqt_return": ("polar_select", "bqt_result", "bjt_result"),
    "bqt_model": ("bqt_return", "polar_closed", "polar_recover"),
}
RECORD = ("BQtResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
STATEMENTS = {
    "BQtSide": ("BVLeft", "BVMarked"),
    "bqt_cells": ("BQtSide", "BCuDouble", "BVMarked", "BARead", "CountRead", SUM, ROW),
    "bqt_exchange": ("BCuCorners", "BCuDouble", "BUClosed", "BUFree", "BUPoint", "BUSpan"),
    "bqt_jump": ("BUCoeff", "BORepeat", "BVCell", "BVMarked", "BPyStep", "BVOutside"),
    "BQtFace": ("BARead", "BCuTrace", "BPyStep", "BQtSide", "BUCoeff", "BUFree", "BUPoint",
                "BUSpan", "BVCell", "BVFresh", "BVInsert", "BVLeft", "BVPick", "CountRead", SUM, MUL, ROW),
    "bqt_face": ("BCuCorners", "BCuDouble", "BCuList", "BVPick", "BUFree", "BQtFace", "BVOutside", POWER),
    "BQtRoom": ("BPtMark", "BSimRange", "BUFree", "BUSpan", "BVAt", "BVFresh", "BVInsert", "CountPrime", "Within"),
    "bqt_room": ("BCuList", "BVList", "BORepeat", "BUCoeff", "BUClosed", "BUFree", "BQtRoom", "BVOutside"),
    "BQtMix": ("BKAt", SUM, MUL, COUNT),
    "bqt_mix": ("BOData", "BOTotal", "BQtMix", "CountDivision", "Within", MUL, SUM, ROW),
    "bqt_same": ("BOData", "BQtMix", ROW),
    "bqt_error": ("BEBox", "BORepeat", "BUCoeff", "Within", SUM),
    "bqt_compare": ("BEBox", "Whole", SUM, MUL),
    "BQtAccuracy": ("BEBox", "BOTotal", "BQtMix", "CountDivision", "Within", SUM, MUL, ROW),
    "BQtPair": ("BCuCorners", "BCuDouble", "BODiv", "BORepeat", "BQtAccuracy", "BQtFace",
                "BQtRoom", "BUCoeff", "BUSpan", "BVInsert", "BVOutside", "BVPick", POWER),
    "BQtResult": ("BJtResult", "BORepeat", "BQtAccuracy", "BQtPair", "BUCoeff", "BUFree",
                  "BUIndependent", "BUMask", "BUPoint", "BVPick"),
    "bqt_return": RECORD,
    "bqt_model": RECORD,
}
NO_CLAIM = ("BUClaim", "BUBSD", "BOThin", "BOFades", "BUIndependent")
NEITHER = NO_CLAIM + ("BUFree",)
INDEPENDENT = {
    **{n: NEITHER for n in (
        "BQtSide", "bqt_cells", "bqt_jump", "bqt_columns", "bqt_window", "bqt_move",
        "bqt_next", "bqt_resolve", "bqt_mix", "bqt_same", "bqt_error", "bqt_compare",
        "BQtAccuracy", "bqt_accuracy")},
    **{n: NO_CLAIM for n in ("bqt_exchange", "BQtFace", "bqt_face", "BQtRoom", "bqt_room",
                             "BQtPair", "bqt_pair")},
    "BQtMix": NEITHER + ("BEBox", "BUCoeff", "BPtMark"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed recovery reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed recovery files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bqt_return", "bqt_model")}
DIRECT["bqt_return"] = ("polar_select", "bqt_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bqt_result without the bqt_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed recovery kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bjt_result directly. Compare every inherited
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
