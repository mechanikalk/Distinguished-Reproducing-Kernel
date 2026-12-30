"""Audit the reflection using the same checker as the point results.

--build [BRModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-companion"))
import check_companion as supplier
from check_companion import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-reflect"
SAVED = ROOT / "verification/bsd-reflect"
PREFIX = "BR"
ENTRY, MODEL, RESULT = (NS + n for n in ("br_return", "br_model", "BRResult"))
LEDGER_KEY = "companion_summary_sha256"
BSD_LEDGER = "42cb4731a305fe7d6718c0d4edfe846c0be6f288b49476c95be5c67622a4f227"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"


ROUTES = {
    "br_return": ("polar_select", "br_result", "bz_result", "bh_one", "by_family", "bz_law"),
    "br_model": ("br_return", "polar_closed", "polar_recover"),
    "br_result": ("br_fixed", "br_seven", "br_move", "br_run"),
    "br_seven": ("br_seed", "bz_odd", "bp_odd_product"),
    "br_move": ("br_scan", "br_run", "by_coord"),
    "br_scan": ("br_pair", "by_meet", "by_turn"),
    "br_pair": ("bz_trace", "bm_cancel", "bm_shift", "bm_zero"),
    "br_run": ("bp_list", "br_outside", "br_step", "bp_divides", "bp_drop", "row_count_descent"),
    "br_step": ("br_live", "br_tangent", "bp_grow", "bp_slope_contact"),
    "br_tangent": ("bp_square_gap", "bp_grid"),
    "br_live": ("bp_odd_product", "bp_even_times"),
    "br_fixed": ("br_parameters", "br_member", "br_loop", "br_half", "bz_extra", "bsd_points"),
    "br_member": ("br_law", "br_test"),
    "br_law": ("br_generate", "br_value", "br_side", "br_read", "br_dual"),
    "br_generate": ("br_all", "br_minimum", "br_blank", "br_escape", "br_reach"),
    "br_all": ("bg_original", "bh_anchor", "br_start", "br_pull"),
    "br_minimum": ("bp_contact_live", "br_inverse", "br_start", "br_pull"),
    "br_escape": ("br_reach", "br_list", "br_send"),
    "br_reach": ("br_turn", "br_start", "br_pull", "br_inverse"),
    "br_loop": ("bp_double", "bg_third", "bp_swap"),
    "br_start": ("br_vertical", "br_send"),
    "br_incidence": ("br_third", "br_send", "br_inverse"),
    "br_send": ("br_point", "br_cube", NS.removesuffix("RH.") + "hs_cube_product"),
    "br_third": ("br_line_at", "br_contact"),
    "br_value": ("br_slope", "br_send", "bsd_pullback"),
    "br_dual": ("bsd_pullback", "bs_neg_sq"),
    "br_side": ("br_reach", "bm_zero", "bj_change"),
    "br_half": ("bz_odd", "bp_odd_one"),
    "br_read": ("br_fit", "by_fit", "bm_cancel"),
}
STATEMENTS = {
    "br_return": ("BRResult",),
    "br_model": ("BRResult",),
    "BRResult": ("BRFixed", "BRMove", "BRSeven", "BRRun", "BROdd", "BJPoint", "Whole"),
    "BRSeven": ("BRScan", "BRRead", "BRRun", "BJPoint", "BZClass", "BSDOrderOne", "HVSequence"),
    "BRMove": ("BRScan", "BJPoint", "BRRun", "BROdd", "BSDOrderOne", "HVSequence"),
    "BRScan": ("BMFit", "ZRational", SUM, MUL),
    "BRRun": ("BRVisit", "BHReach", "BJPoint", "IndexSum"),
    "BRVisit": ("BJPoint", "BJThird"),
    "BROdd": ("BPEven", "Whole", MUL),
    "br_pair": ("BSDOrderOne", "BMFit", "BPTrace"),
    "br_scan": ("BRScan", "BSDOrderOne", "BYChord"),
    "br_tangent": ("BJPoint", "BPContact"),
    "BRFixed": ("BZResult", "BRMember", "BHOne", "BJPoint", "BYFamily", "BZLaw", "BZDual",
                 "BDLaw", "BRRead", "BMFit", "BSDOrderOne", "HVSequence", "ZRational", CUBE),
    "BRMember": ("BRLaw", "BHOne", "BFBy", "BRRead", "HVSequence", "BSDOrderOne"),
    "BRLaw": ("BJPoint", "BPSquare", "BZDual", "BHOne", "BHReach", "BJGap", "BRRead",
              "BSDOrderOne", "HVSequence", "ZRational", MUL, SUM),
    "BRRead": ("BMFit", "ZRational", MUL),
    "BRScale": ("ZRational", MUL, CUBE),
    "BRLoop": ("BJPoint", "BJThird"),
    "br_incidence": ("BRScale", "BJPoint", "BJThird"),
    "br_generate": ("BRScale", "BRLoop", "BHOne"),
    "br_escape": ("BRScale", "BHOne", "BJPoint", "BHReach", "IndexSum"),
    "br_dual": ("BZDual", "BJPoint", CUBE, SUM),
    "br_value": ("BJPoint", "ZRational", MUL),
    "br_side": ("BJGap", "BJTrace", "BHReach", "BSDOrderOne"),
    "br_test": ("BRLaw", "BRRead", "BHOne", "BSDOrderOne"),
}
TABLE = ("BSDOrderOne", "BMFit", "BJGap", "BJChange", "BRRead", "BJTrace", "BPTrace")
LINES = ("BJPoint", "BJThird", "BYChord", "BHReach", "BHOne", "BRLoop", "BHClosed")
INDEPENDENT = {
    "BRScan": LINES + ("BSDOrderOne", "BZDual", "BZClass", "BRRead", "BROdd", "BRRun", "BRVisit"),
    "BRVisit": TABLE + ("BRScan", "BHReach", "BROdd", "BRRun", "BPEven", "BPVisit"),
    "BRRun": TABLE + ("BRScan", "BROdd", "BPEven"),
    "BROdd": TABLE + LINES + ("BRScan", "BRVisit", "BRRun"),
    "br_run": TABLE + ("BRScan", "BRMove", "BRSeven", "br_seed", "br_generate", "br_read"),
    "br_scan": ("BRRun", "BROdd", "br_seed", "br_run", "br_seven", "br_read"),
    "br_pair": LINES + ("BRScan", "BRRead", "BROdd", "BRRun", "br_seed"),
    "br_seed": TABLE + ("BRScan", "BROdd", "BRRun"),
    "BRRead": LINES + ("BSDOrderOne", "BZDual", "BZClass", "BPSquare", "BRScale", "BFBy"),
    "BRScale": TABLE + LINES + ("BZDual", "BZClass"),
    "BRLoop": TABLE + ("BHOne", "BRScale", "BZDual"),
    "br_value": TABLE + ("BRLoop", "BHOne", "BZDual", "br_generate"),
    "br_dual": TABLE + ("BRLoop", "BHOne", "br_value", "BRScale", "br_generate"),
    "br_generate": TABLE + ("BZDual", "br_dual", "br_read", "BRLaw", "br_slope"),
    "br_list": TABLE + LINES + ("BRScale", "BZDual"),
    "br_incidence": TABLE + ("BRLoop", "BHOne", "BZDual", "BHReach"),
    "br_read": ("BHOne", "BHReach", "BZDual", "BRScale", "br_value", "br_generate"),
    "br_side": ("br_read", "br_generate", "br_value", "BZDual"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed companion reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed companion files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed companion kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
