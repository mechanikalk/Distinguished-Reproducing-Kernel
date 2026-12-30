"""Audit the line comparisons using the same checker as the point results.

--build [BJModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-four"))
import check_four as four
from check_four import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-lines"
SAVED = ROOT / "verification/bsd-lines"
PREFIX = "BJ"
ENTRY, MODEL, RESULT = (NS + n for n in ("bj_return", "bj_model", "BJResult"))
LEDGER_KEY = "four_summary_sha256"
BSD_LEDGER = "ca686ec5d8b9791d80c9fd3c1482c42f262440f045db2e8d6d29035f5a2f4acf"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM, AXIS = PROFILE + "IntrinsicSum", PROFILE + "OrbitPlane.Aligned"
MUL = NS.removesuffix("RH.") + "am_mul"

ROUTES = {
    "bj_return": ("polar_select", "bf_result", "bj_reach", "bj_control", "bj_laws", "bj_choice",
                  "bj_visible", "bj_change", "bj_mirror", "bj_reference"),
    "bj_model": ("bj_return", "polar_closed", "polar_recover"),
    "bj_reach": ("bp_anchor", "bp_swap"),
    "bj_equal": ("bj_neutral", "bp_slope"),
    "bj_control": ("bj_equal", "bj_vertical", "bj_compare"),
    "bj_laws": ("bj_step", "bj_line", "bj_cycle", "bj_other", "bj_two", "bj_bits", "bp_slope"),
    "bj_choice": ("bj_trace", "bj_interchange"),
    "bj_factor": ("bi_shift", "bi_shift_total"),
    "bj_change": ("bj_scale", "bj_factor", "hj_trace", "bsd_prime_trial"),
    "bj_mirror": ("bj_scale", "bj_pair", "bp_pair", "bi_shift"),
    "bj_visible": ("bj_equal", "bj_trace", "bj_compare"),
}
STATEMENTS = {
    "bj_return": ("BJResult",),
    "bj_model": ("BJResult",),
    "BJPoint": ("ZRational", "FibrePoint"),
    "BJThird": ("BPLineAt", "BPContact", SUM, MUL),
    "BJRule": ("BJPoint", "BJThird"),
    "BJReach": ("BJPoint", "BJThird"),
    "BJControl": ("BJRule", "BJVertical", "BFEven", "BJPoint"),
    "BJChoice": ("BJRule",),
    "BJAll": ("BJRule",),
    "BJAtAnchor": ("BJRule",),
    "BJTrace": ("BPTrace", "BPSquare"),
    "BJScale": ("BIShift", MUL),
    "BJMirror": ("BJScale", MUL, AXIS),
    "BJChange": ("BJScale", SUM, MUL),
    "BJGap": ("BJChange", "BPSquare"),
    "BJVisible": ("BJAll", "BJAtAnchor", "BJChange", "BPTrace", "BJRule", "BJGap",
                  "BFEven", "BSRelated", "BSAgree", "BJPoint"),
    "BJResult": ("BFResult", "BJReach", "BJChoice", "BJControl", "BJRule", "BJTrace", "BFEven",
                 "HVSequence", "BJMirror", "BIBalance", "BISplit", "BFExact", "BJVisible",
                 "BSDOrderOne", "BIOrderTwo"),
}
INDEPENDENT = {
    "BJRule": ("BJVertical", "BJReach", "BJTrace", "BPFromContact", "BPThird", "BSRelated",
               "BSAgree", "BFEven", "BFExact", "BPTrace", "BPSquare", "BJChange", "BJScale"),
    "BJChoice": ("BJControl", "BFEven", "BJTrace", "BPSquare", "BFExact"),
    "BJAll": ("BJAtAnchor", "BFEven", "BSAgree", "BSRelated", "BJTrace", "BJGap"),
    "BJAtAnchor": ("BJAll", "BFEven", "BSAgree", "BSRelated", "BJTrace", "BJGap"),
    "BJTrace": ("BJRule", "BJGap", "BJChange", "FibrePoint", "BFEven"),
    "BJGap": ("BJTrace", "BPTrace", "FibrePoint", "BSRelated", "BFEven", "BJRule", "BSAgree"),
    "BJScale": ("NormAt", "HVAt", "BJMirror", "BJChange", "BPTrace", "BJTrace"),
    "bj_reach": ("BJRule", "BFExact", "BFEven", "BSAgree"),
    "bj_equal": ("BFExact", "BFEven", "BSAgree", "BJTrace", "bj_control"),
    "bj_mirror": ("BJChoice", "BJRule", "BPTrace", "FibrePoint", "BJChange"),
    "bj_change": ("BJRule", "BFEven", "BSAgree", "BFExact", "BJMirror"),
    "bj_laws": ("bj_choice", "bj_control", "bj_mirror", "bj_change"),
}


def summary():
    raw = (four.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed four-class reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=four)
    require(fingerprints(sources) == summary()["sources"], "Changed four-class sources")
    return sources


# Test the inherited readings as well. The parent checks BPTrace,
# BPSquare and BSAgree, along with the entire earlier chain.
INHERITED_INDEPENDENT = {
    "BFEven": ("BJRule", "BJTrace", "BPTrace", "BPSquare", "BSAgree", "BJGap"),
    "BIShift": ("BJScale", "BJMirror", "NormAt", "BPTrace", "FibrePoint"),
}


def check_predecessors(data, records):
    for name, forbidden in INHERITED_INDEPENDENT.items():
        scope = points.lock.closure(data, NS + name)
        require(not any(NS + n in scope for n in forbidden), "Dependent measurements in " + name)
    raw = gzip.decompress((four.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed four-class kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    four.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
