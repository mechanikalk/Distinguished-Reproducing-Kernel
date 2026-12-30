"""Audit the chord comparisons using the same checker as the point results.

--build [BMModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-sources"))
import check_sources as supplier
from check_sources import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-match"
SAVED = ROOT / "verification/bsd-match"
PREFIX = "BM"
ENTRY, MODEL, RESULT = (NS + n for n in ("bm_return", "bm_model", "BMResult"))
LEDGER_KEY = "sources_summary_sha256"
BSD_LEDGER = "280e5c3d12f4a4b895fd4057162f2002615043e0bae7ead1742ef359918f592a"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM, AXIS = PROFILE + "IntrinsicSum", PROFILE + "OrbitPlane.Aligned"
MUL = NS.removesuffix("RH.") + "am_mul"

ROUTES = {
    "bm_return": ("polar_select", "bg_result", "bg_anchor", "bm_law", "bm_rank", "bm_order", "bm_one"),
    "bm_model": ("bm_return", "polar_closed", "polar_recover"),
    "bm_fit": ("bm_slope", "bm_cancel", "bm_shift", "bj_change", "bp_read"),
    "bm_shift": ("bj_scale", "bsd_prime_trial", "hj_trace"),
    "bm_slope": ("bp_weight",),
    "bm_rank": ("bsd_one_cell", "bsd_junction", "bm_zero"),
    "bm_zero": ("hv_unique", "bsd_prime_trial"),
    "bm_order": ("bm_fit", "bm_zero"),
    "bm_one": ("bm_side", "bm_rule", "bj_change"),
    "bm_law": ("bsd_family", "bm_one", "bm_rank", "bm_order"),
}
STATEMENTS = {
    "bm_return": ("BMResult",),
    "bm_model": ("BMResult",),
    "BMFit": ("BJChange", MUL),
    "BMRank": ("BSDRankOne", AXIS, MUL),
    "BMLaw": ("HVCopy", "HQTwin", "BSDOrderOne", "BMRank", "BGPair", "BMFit", "BGOne", "BJGap", SUM),
    "BMResult": ("BGResult", "BGPair", "BMFit", "BMLaw", "BSDOrderOne", "BSDCubic", "HVSequence"),
    "bm_fit": ("BGPair", "BMFit", SUM),
    "bm_order": ("BGPair", "BMFit", "BSDOrderOne"),
    "bm_rank": ("BSDOrderOne", "BMRank"),
}
INDEPENDENT = {
    "BMFit": ("BGPair", "BPTrace", "BJTrace", "BJGap", "BPContact", "BJPoint", "FibrePoint",
              "BGOne", "BPSquare", "BSDOrderOne", "BSDRankOne", "BMRank", "BSDHidden"),
    "BMRank": ("BJChange", "BMFit", "BPTrace", "BJTrace", "BJGap", "BGOne", "FibrePoint",
               "BSDOrderOne", "BSDHidden", "BGPair"),
    "bm_shift": ("BMFit", "BGPair", "FibrePoint", "BGOne", "BSDOrderOne", "BSDRankOne"),
    "bm_cancel": ("BJChange", "BGPair", "FibrePoint", "BSDOrderOne", "BMFit"),
    "bm_fit": ("BMRank", "BGOne", "BSDOrderOne", "BSDRankOne", "BJGap", "bm_zero"),
    "bm_rank": ("BMFit", "BGOne", "BJGap", "BJChange", "BGPair", "bm_fit"),
    "bm_one": ("BMRank", "BMFit", "BGPair", "bm_fit", "bm_rank", "BSDOrderOne"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed tangent source reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed source classification files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed tangent source kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
