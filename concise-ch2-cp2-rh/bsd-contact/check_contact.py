"""Audit rational contact recovery using the same checker as the point results.

--build [BCModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-points"))
import check_points as points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-contact"
SAVED = ROOT / "verification/bsd-contact"
PREFIX = "BC"
ENTRY, MODEL, RESULT = (NS + n for n in ("bc_return", "bc_model", "BCResult"))
LEDGER_KEY = "points_summary_sha256"
BSD_LEDGER = "c881d3a9dec3df87d9f867bbffd4a4a68fdb938997fe75bb941919c33481e31c"
BRANCH = sys.modules[__name__]

ROUTES = {
    "bc_return": ("polar_select", "bp_result", "bc_raw", "bc_iff", "bc_unit_test", "bp_infinite"),
    "bc_model": ("bc_return", "polar_closed", "polar_recover"),
    "bc_raw": ("bc_necessary", "bc_recover", "bp_obstruction", "bp_filter"),
    "bc_necessary": ("bc_factor", "bc_step", "bc_ratio", "bp_double"),
    "bc_recover": ("bc_factor", "bc_step", "bc_back"),
    "bc_back": ("bc_gap", "bp_cut", "bp_repeat"),
    "bc_unit_test": ("bc_six", "bp_norm_descent"),
}
STATEMENTS = {
    "bc_return": ("BCResult",),
    "bc_model": ("BCResult",),
    "BCResult": ("BPResult", "BCSecond", "BPTrace", "BPSquare", "BPFromContact",
                 "FibrePoint", "BPVisit", "IndexSum"),
    "BCSecond": ("BPSquare", "ZRational"),
    "bc_raw": ("BPFromContact", "BPTrace", "BPSquare", "BCSecond"),
    "bc_iff": ("BPFromContact", "BPTrace", "FibrePoint", "BCSecond"),
}
INDEPENDENT = {
    "BCSecond": ("BPFromContact", "BPContact", "BPColumn", "BPTrace", "FibrePoint", "BPVisit"),
    "bc_gap": ("BPContact", "FibrePoint", "BPFromContact", "ProbeTrace"),
    "bc_step": ("FibrePoint", "BPContact", "ProbeTrace", "BPSquare"),
    "bc_unit_test": ("FibrePoint", "BPFromContact", "ProbeTrace", "BCSecond"),
    "bc_recover": ("bc_necessary", "bc_raw", "bp_obstruction", "bp_filter", "bp_triple"),
    "bc_necessary": ("bc_recover", "bc_raw", "bc_back"),
}


def summary():
    raw = (points.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed rational point reference")
    return json.loads(raw)


def predecessors():
    sources = points.files()
    require(fingerprints(sources) == summary()["sources"], "Changed point sources")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((points.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed rational point kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    points.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
