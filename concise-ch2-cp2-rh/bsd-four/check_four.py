"""Audit the four rational point classes using the same checker as the point results.

--build [BFModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-split"))
import check_split as split
from check_split import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-four"
SAVED = ROOT / "verification/bsd-four"
PREFIX = "BF"
ENTRY, MODEL, RESULT = (NS + n for n in ("bf_return", "bf_model", "BFResult"))
LEDGER_KEY = "split_summary_sha256"
BSD_LEDGER = "6ae02589797b92fe10da18de279139db97669c408e98444dd6e76c8acb9eeb4b"
BRANCH = sys.modules[__name__]

ROUTES = {
    "bf_return": ("polar_select", "bs_result", "bf_exact", "bf_orbit", "bsd_coefficient", "bp_exclude"),
    "bf_orbit": ("bf_flip", "bf_join"),
    "bf_model": ("bf_return", "polar_closed", "polar_recover"),
    "bf_exact": ("bf_anchor", "bf_cover", "bf_table", "bf_patterns", "bf_separate", "bp_escape"),
    "bf_anchor": ("bp_anchor", "bf_distance", "bf_exchange", "bp_third_unique"),
    "bf_exchange": ("bf_reference", "bf_transfer", "bs_strip"),
    "bf_distance": ("bf_anchor_sum", "bf_first", "bp_separate", "bp_weight"),
    "bf_cover": ("bf_short", "bp_filter"),
    "bf_short": ("bf_trace", "bf_second", "bc_iff", "bp_filter"),
    "bf_trace": ("bf_trace_sign", "bf_trace_twelve", "bf_trace_factor", "bf_trace_agree"),
    "bf_first": ("bf_candidates", "bf_norm_first", "bf_partner"),
    "bf_second": ("bf_candidates", "bf_norm_second", "bf_norm_two"),
    "bf_candidates": ("bf_count", "bf_twelve", "bf_remove", "count_euclid"),
    "bf_count": ("bf_count_divisor", "bf_count_reduce", "bf_count_clear", "bf_count_common",
                 "bf_count_return", "bf_count_slope", "count_gcd", "count_greatest"),
    "bf_norm_first": ("bf_norm_clear", "bf_norm_descent", "bp_norm_descent"),
    "bf_norm_second": ("bf_norm_clear", "bf_norm_descent", "bp_norm_descent"),
    "bf_table": ("bs_neutral",),
    "bf_separate": ("bs_neutral",),
}
STATEMENTS = {
    "bf_return": ("BFResult",),
    "bf_model": ("BFResult",),
    "BFResult": ("BSResult", "BSDCubic", "BIBalance", "BSVisible", "BISplit", "BFExact", "BFOrbit",
                 "BSDOrderOne", "BIOrderTwo", "FibrePoint", "HVSequence"),
    "BFExact": ("BSReading", "BFAnchor", "BFPatterns", "BFTable", "BFCover", "BPTrace",
                "BPSquare", "BFEven", "BSAgree", "BSRelated", "FibrePoint"),
    "BFAnchor": ("BPMatch", "BFExchange", "FibrePoint", "BPSquare"),
    "BFExchange": ("BSAgree", "BPFromContact"),
    "BFOrbit": ("BPMatch", "BSRelated", "BPFromContact", "BFEven", "BPTrace", "BPSquare"),
    "BFPatterns": ("FibrePoint", "BPFromContact", "BFEven", "BPSquare", "BPTrace"),
    "BFTable": ("BPSquare", "BFEven", "BSAgree", "BPFromContact"),
    "BFEven": ("BPFromContact", "BSRelated"),
    "BFCover": ("BSAgree", "BPSquare", "BPFromContact"),
    "BFCandidates": ("BPSquare", "BFBy"),
    "bf_count": ("CountDvd", "BFBy", "BPSquare", "BFTest"),
}
INDEPENDENT = {
    "BFEven": ("BSAgree", "BSSquare", "BSRow", "BPTrace", "BPSquare", "BFTable", "BFExact",
               "BIRankTwo", "BSDOrderOne", "BFExchange"),
    "BFOrbit": ("BSAgree", "BSSquare", "BFExact", "BSLine", "HMEigen", "BIRankTwo", "BSDOrderOne"),
    "bf_count": ("BSAgree", "FibrePoint", "BPFromContact", "BFTable", "bf_norm_descent"),
    "bf_norm_descent": ("bf_count", "BFTest", "FibrePoint", "BSAgree"),
    "bf_transfer": ("bf_table", "bf_count", "bf_first", "bf_second"),
    "bf_cover": ("bf_table", "bf_patterns", "bf_exact"),
    "bf_norm_first": ("bf_norm_second",),
    "bf_norm_second": ("bf_norm_first",),
}


def summary():
    raw = (split.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed split reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=split)
    require(fingerprints(sources) == summary()["sources"], "Changed split sources")
    return sources


# The shared checker builds scopes for new declarations only. Apply
# the same separation test to the three inherited observables as well.
INHERITED_INDEPENDENT = {
    "BPTrace": ("BFEven", "BSRelated", "BPSquare", "BFTable", "BPFromContact"),
    "BPSquare": ("BFEven", "BSRelated", "BPTrace", "BFTable"),
    "BSAgree": ("BFEven", "BPTrace", "BPFromContact", "BSRelated", "BFTable"),
}


def check_predecessors(data, records):
    for name, forbidden in INHERITED_INDEPENDENT.items():
        scope = points.lock.closure(data, NS + name)
        require(not any(NS + n in scope for n in forbidden), "Dependent measurements in " + name)
    raw = gzip.decompress((split.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed split kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    split.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
