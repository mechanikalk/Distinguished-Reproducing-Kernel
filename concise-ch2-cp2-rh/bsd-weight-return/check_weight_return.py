"""Audit negative weight transfer through divisor passes.

--build [BWyModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-sign-return"))
import check_sign_return as supplier
from check_sign_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-weight-return"
PREFIX = "BWy"
ENTRY, MODEL, RESULT = (NS + n for n in ("bwy_return", "bwy_model", "BWyResult"))
CORE_ENTRY = NS + "bwy_direct"
LEDGER_KEY = "sign_return_summary_sha256"
BSD_LEDGER = "588c4f059241b15e251f2a73b5c103999ccfa9258a6e7577f5e11491f403bbeb"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bwy_square_data": ("bwy_square_prev", "bds_bound"),
    "bwy_square_step": ("bwy_square_prev", "bds_bound"),
    "bwy_square_scan": ("bwy_square_step",),
    "bwy_square": ("bwy_square_scan", "bwy_square_data", "be_order"),
    "bwy_error_same": ("bnp_power_prime", "bsp_avoid_move", "bnp_power_move"),
    "bwy_error": ("bwy_error_same", "bpy_column", "bu_reading"),
    "bwy_error_read": ("bwy_error",),
    "bwy_decay_prime": ("bpy_column", "bwy_error_read", "bk_unit"),
    "bwy_decay_power": ("bpy_column", "bwy_error_read", "be_order"),
    "bwy_decay_map": ("bwy_decay_prime", "bwy_decay_power"),
    "bwy_decay": ("bwy_square", "bwy_error", "bws_pack", "bws_inj", "bwy_decay_map", "be_skip"),
    "bwy_pay": ("bwy_pay_room", "bwy_pay_exact", "bws_pay_balance", "be_order"),
    "bwy_term": ("bpy_full", "bv_power", "be_column_box", "bws_entry", "bwy_pay", "bwy_error_read"),
    "bwy_map": ("bws_live_entry", "bwy_room", "bwy_term"),
    "bwy_inj": ("bnp_power_prime",),
    "bwy_scan": ("bk_sum", "bwy_sum"),
    "bwy_pack": ("bwy_map", "bwy_scan", "bwy_inj", "bws_pack", "bws_charge", "bsp_tail_prefix"),
    "bwy_step": ("bwy_pack", "bwy_decay", "bwy_error"),
    "bwy_transfer_cut": ("bu_mask", "bds_bound"),
    "bwy_bound": ("bwy_step", "bwy_transfer_cut"),
    "bwy_direct": ("bwy_bound", "polar_select"),
    "bwy_support_prefix": ("bsz_scan_le", "bws_charge"),
    "bwy_support_mass": ("bwy_support_prefix", "ba_supply"),
    "bwy_transfer_keep": ("bwy_support_mass", "bwy_transfer_prefix"),
    "bwy_transfer_base": ("bws_together", "bwy_transfer_prefix", "bwy_support_prefix"),
    "bwy_lift": ("ba_supply", "bsp_tail_prefix", "be_skip", "be_order"),
    "bwy_transfer_next": ("bwy_step", "bwy_lift", "bwy_transfer_keep", "bwy_transfer_cut"),
    "bwy_transfer_mass": ("bwy_transfer_next", "bwy_transfer_base"),
    "bwy_transfer": ("bwy_transfer_mass", "bws_tail"),
    "bwy_restrict": ("bws_together", "bv_join"),
    "bwy_run_mass": ("bwy_transfer_mass", "bwy_support_mass", "bnp_power_prime"),
    "bwy_run": ("bwy_run_mass", "bwy_restrict", "bwy_transfer_mass", "bws_chain", "bnp_support",
                "bpy_steps", "bv_pick"),
    "bwy_split": ("bwy_run", "bu_begin"),
    "bwy_start": ("bwy_run", "bwy_transfer"),
    "bwy_claim": ("bwy_split", "bwy_start"),
    "bwy_result": ("bwy_run", "bwy_split", "bwy_start", "bwy_claim", "bwy_transfer_mass"),
    "bwy_return": ("bwy_direct", "bwy_result", "blj_result", "blj_prime", "bdr_result", "blo_result",
                   "bwy_split", "bwy_step", "polar_select"),
    "bwy_model": ("bwy_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BWySum": (SUM,),
    "BWyError": ("BSpAvoid", "CountPrime", SUM, MUL),
    "bwy_error": ("BWyError", "BUCoeff", "BORepeat", "BOData"),
    "bwy_decay": ("BWyError", "BOScan", "BUCoeff", "BACovers", SUM, MUL),
    "bwy_term": ("BWyError", "BUCoeff", "BODiv", "BNpPart", SUM, MUL),
    "bwy_pack": ("BWyError", "BACharge", "BODiv", "BOScan"),
    "bwy_step": ("BUCoeff", "BUMask", "BORepeat", "BACharge", "BNpOnly", "BODiv", "BSpRough", SUM, MUL),
    "BWyBound": ("BUCoeff", "BUMask", "BORepeat", "BACharge", "BNpOnly", "BODiv", "BSpRough",
                 "BOScan", "BACovers", "CountDvd", SUM, MUL),
    "bwy_direct": ("BWyBound",),
    "bwy_support_mass": ("BAUnbounded", "BOData"),
    "bwy_lift": ("BAUnbounded", "BACharge", "BOScan", SUM, MUL),
    "bwy_transfer_mass": ("BAUnbounded", "BNpOnly", "BSpRough", "BORepeat", "BUCoeff"),
    "bwy_transfer": ("BOThin", "BAUnbounded", "BNpOnly", "BSpRough", "BORepeat", "BUCoeff"),
    "bwy_run_mass": ("BWsRun", "BAUnbounded", "BUCoeff", "BORepeat", "BSpRough"),
    "bwy_run": ("BWsRun", "BUIndependent", "BAUnbounded", "BUCoeff", "BORepeat", "BSpRough"),
    "bwy_split": ("BWsRun", "BUIndependent", "BUMask"),
    "bwy_start": ("BWsRun", "BOFades", "BUCoeff"),
    "bwy_claim": ("BWsRun", "BOFades", "BUClaim", "BUCoeff"),
    "BWyCore": ("BWyBound", "BUIndependent", "BWsRun", "BOFades", "BUClaim", "BUCoeff",
                "BORepeat", "BAUnbounded", "BSpRough"),
    "BWyResult": ("BLjResult", "BWyCore"),
    "bwy_return": ("BWyResult",),
    "bwy_model": ("BWyResult",),
}
NO_RANK = ("BUBSD", "BUClaim", "BUChain", "BUIndependent", "BUFree", "BLoChain")
INDEPENDENT = {
    **{n: NO_RANK + ("BOThin", "BOFades", "BWsRun", "BAUnbounded") for n in (
        "bwy_square", "bwy_decay", "bwy_term", "bwy_pack", "bwy_step", "bwy_direct")},
    "bwy_transfer_mass": NO_RANK + ("BOFades", "BWsRun"),
    "bwy_transfer": NO_RANK,
    "bwy_split": ("BUBSD", "BUClaim", "BOFades", "bwy_start", "bwy_transfer", "bws_rank"),
    "bwy_result": ("BUBSD", "BLjResult", "BDrResult", "BLoResult", "blj_return"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed sign_return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed sign_return files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bwy_return", "bwy_model")}
DIRECT["bwy_return"] = ("bwy_direct", "bwy_result", "blj_result", "blj_prime", "bdr_result", "blo_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bwy_result without the bwy_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed sign_return kernel")
    rows, proofs, *_ = json.loads(raw)
    # The aggregate calls blj_result directly. Compare every inherited
    # declaration and proof except the previous two returns and model wrapper,
    # which only occur in the pinned supplier's own kernel.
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
