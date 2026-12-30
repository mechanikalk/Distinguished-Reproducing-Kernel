"""Check the unmodified grid prefixes, span recovery and square separation.

--build [BYeModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-probe-return"))
import check_probe_return as supplier
from check_probe_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-grid-prefix"
PREFIX = "BYe"
ENTRY, MODEL, RESULT = (NS + n for n in ("bye_return", "bye_model", "BYeResult"))
CORE_ENTRY = NS + "bye_direct"
LEDGER_KEY = "probe_return_summary_sha256"
BSD_LEDGER = "6e6503605717d29466bb59335d6cace88de69ddcd5d1822654df532b7acabe7b"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


DIRECT = {
    "bye_scan": ("bu_decide", "bv_scan", "bb_hit", "count_read_unique", "count_read_exists"),
    "bye_step": ("count_read_cases", "count_read_unique", "bb_hit"),
    "bye_rise": ("bye_scan", "bye_step"),
    "bye_point": ("bye_rise", "bce_hit", "bce_seen", "bb_hit"),
    "bye_window": ("bye_point", "bzk_extend"),
    "bye_span": ("bce_prime", "bvi_view", "rr_sign_square", "bye_window"),
    "bye_rank": ("bye_span", "bzk_lift", "bzk_restore"),
    "bye_end": ("bb_label", "bo_prime", "bgd_jump"),
    "bye_grid": ("bye_scan", "bye_window", "bye_end"),
    "bye_half": ("bds_harmonic_add",),
    "bye_large": ("bds_harmonic_add", "bk_upper"),
    "bye_column": ("bcu_reverse", "ba_cells", "bv_seen", "bor_cells", "bye_half"),
    "bye_pins": ("bdr_drop", "bu_replace", "bv_separate", "bye_column", "bgd_pair", "bgd_equal"),
    "bye_self": ("bye_scan",),
    "bye_close": ("bye_step", "bye_large", "bq_box_diff"),
    "bye_copy": ("bgd_coeff_hit", "bv_scan"),
    "bye_match": ("bye_self", "bye_copy", "bye_close"),
    "bye_compare": ("bye_match", "bye_close", "bgd_same"),
    "bye_change": ("bk_next", "bmag_size_data"),
    "bye_quarter": ("bce_after", "bsm_charge"),
    "bye_joint": ("bye_pins", "bye_quarter", "bcv_first", "bye_grid", "bye_change", "bye_compare"),
    "bye_core": ("bye_joint", "bye_grid", "bye_span", "bye_rank", "bzk_step", "bvi_view",
                 "rr_sign_square", "bwn_shift", "bwn_chord", "bwn_square", "bvi_read"),
    "bye_direct": ("polar_select", "bye_core", MEMBER),
    "bye_return": ("bye_direct", "byd_core", "byd_joint", "byd_flat", MEMBER),
}
ROUTES = {
    "bye_rank": ("BYeSpan", "BBSection", "CountRead", "ReadStep", "bzk_step", "BUFree"),
    "bye_joint": ("BUCoeff", "bdr_drop", "bye_large", "BGdJump", "BUChain", "BOTotal"),
    "bye_direct": ("bye_end", "bye_joint", "bye_rank", "bye_change", "BOThin", "BUIndependent"),
    "bye_return": ("BYdResult", "bye_direct", "byd_rank"),
}
STATEMENTS = {
    "BYeRise": ("CountRead", COUNT, ROW, SUM),
    "BYePoint": ("BVCell", "BYeRise", "Within"),
    "BYeSpan": ("RRReads", "BBHit", "BCeWide", "BYePoint", "BZkRead", "CountDvd"),
    "bye_rank": ("BZkChain", "BYeSpan", "BUIndependent"),
    "bye_end": ("CountRead", "BBHit", "BUMask", "BORepeat", "BUCoeff", "BGdJump", "BOTotal"),
    "BYeHigh": (COUNT, SUM, "Within"),
    "BYeColumn": ("BYeHigh", "BUPoint", "BVCell", "BQSeen", "BUHit"),
    "BYeClose": (SUM, "Box", "CountRead"),
    "BYeCompare": ("BYeClose", "BGdRange", "BUMask", "BUCoeff", "BGdJump", "BOTotal",
                   "BUChain", "BUIndependent", "BOFades", ROW),
    "BYeGrid": ("CountRead", "BBHit", "BZkRead", "BYePoint", "BUPoint", "BGdJump", "BUCoeff"),
    "BYeJoint": ("BYeGrid", "BYeColumn", "BYeCompare", "BUSpan", "BUFree", "BVOutside",
                 "BGdPins", "BSmSize", "BOScan", "BOTotal", "BORepeat", "BUCoeff"),
    "BYeCore": ("BYeJoint", "BYeGrid", "BYeSpan", "RRReads", "BZkChain", "BZkStep", "BUChain",
                "BUFree", "BUIndependent", "BOFades", "BUCoeff", "BViRead"),
    "bye_direct": ("BYeCore",),
    "BYeResult": ("BYdResult", "BYeCore"),
    "bye_return": ("BYeResult",),
    "bye_model": ("BYeResult",),
}
NO_BOUND = ("BUBSD", "BUClaim", "BOThin", "BOFades", "BViRead")
NO_MARK = ("BVInsert", "BVLeft", "BARead", "BMvRead", "BVPick", "BYdHit")
INDEPENDENT = {
    **{name: NO_BOUND + NO_MARK for name in
       ("BYeSpan", "BYeGrid", "BYeClose", "bye_rise", "bye_window", "bye_span",
        "bye_pins", "bye_match", "bye_end", "bye_change", "bye_quarter")},
    "BYePoint": NO_MARK + ("BUPoint", "BUFree", "BBHit"),
    "bye_rank": NO_BOUND + ("BUCoeff", "BORepeat", "BMvRead", "BYdHit"),
    "bye_direct": ("BUBSD", "BUClaim", "byd_core", "byd_joint", "BYdSpan", "BYdHit", "BMvRead"),
    "BYeCore": NO_MARK + ("BUClaim", "BUBSD"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed probe return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed probe return files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bye_core without the bye_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed probe return kernel")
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
