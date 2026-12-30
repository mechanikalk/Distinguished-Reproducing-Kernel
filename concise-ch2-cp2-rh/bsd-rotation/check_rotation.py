"""Audit the rotation of prime cells and the coefficient test using the same checker as the point results.

--build [BTModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-reversal"))
import check_reversal as supplier
from check_reversal import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-rotation"
SAVED = ROOT / "verification/bsd-rotation"
PREFIX = "BT"
ENTRY, MODEL, RESULT = (NS + n for n in ("bt_return", "bt_model", "BTResult"))
LEDGER_KEY = "reversal_summary_sha256"
BSD_LEDGER = "597baead289496520ec7206c4f7fa094a71de4b05230bef65fa9a2ff0b12e569"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"


ROUTES = {
    "bt_return": ("polar_select", "bt_result", "bw_result", "bt_local", "bt_points", "bt_line"),
    "bt_line": ("bt_agree", "bt_choice", "bt_pair", "bn_third", "bt_join"),
    "bt_model": ("bt_return", "polar_closed", "polar_recover"),
    "bt_local": ("bt_sample", "bt_at", "bt_live", "bt_length", "bt_shift", "bt_pair"),
    "bt_sample": ("bt_supply", "bt_mark", "bt_multiply"),
    "bt_length": ("bt_cube", "bt_three"),
    "bt_shift": ("bt_product", "bt_alternative"),
    "bt_product": ("bt_share", "bt_full", "bt_mark"),
    "bt_share": ("bt_same", "bt_multiply"),
    "bt_full": ("bt_label_pair", "bt_label_out", "bt_label_one", "bt_label_all",
                "bq_pack", "bq_few"),
    "bt_mark": ("bt_at", "bt_decide", "by_counts"),
    "bt_decide": ("bt_tally",),
    "bt_tally": ("bt_zero", "bt_off", "bt_root", "bqp_partition"),
    "bt_zero": ("bt_take", "bt_zero_pair", "bq_roots"),
    "bt_three": ("bt_take", "bt_pick"),
    "bt_off": ("bt_three", "bt_cube", "bt_preserve", "bt_single"),
    "bt_points": ("bt_original", "bt_companion", "bt_positive", "bt_stable",
                  "bt_detect", "bw_track"),
    "bt_detect": ("bt_join", "bt_by", "bt_different", "bt_stable"),
    "bt_different": ("bt_miss", "bt_pair"),
    "bt_stable": ("bt_pass", "bt_shift", "bt_product"),
    "bt_original": ("bf_count",),
    "bt_companion": ("bt_companion_swap",),
}
STATEMENTS = {
    "bt_return": ("BTResult",),
    "bt_model": ("BTResult",),
    "BTResult": ("BWResult", "BNFamily", "BZLaw", "BYCounts", "BWArithmetic",
                 "BWTriple", "BWRemainders", "BTLocal", "BTPoints", "BTLine", SUM, MUL, CUBE),
    "BTLine": ("BJThird", "BFBy", "BTShift", "BTDivisor", "BTSample", "BWChord"),
    "BTLocal": ("BTSample", "BTMark", "BTRoot", "BQCount", "BXProduct", "BTShift", "CountDvd"),
    "BTPoints": ("BTDivisor", "BFBy", "BWCover", "BNBase", "BTChange", "BTDifferent",
                 "BTShift", "BTSample", "BPSquare", "BZPair", "BWChord", "BNSeparate", "BNDistinct"),
    "BTMark": ("BXProduct", "CountDvd", SUM, CUBE),
    "BTShift": ("BTMark", MUL),
    "BTChange": ("BTSample", "BTMark", "BTShift"),
    "BTDifferent": ("BTSample", "BTMark", "BTShift"),
    "BTAction": ("BQCell", "BTNext"),
    "BTZero": ("BQCell",),
    "BTSample": ("CountPrime", "BTSpin", "CountDvd"),
    "BTSpin": ("CongruentCount", CUBE),
    "BTRoot": ("CongruentCount", MUL),
    "BTLabel": ("CongruentCount", MUL),
    "bt_product": ("BTMark", "BTSpin"),
    "bt_shift": ("BTShift", "BTMark"),
    "bt_mark": ("BTRoot", "BTMark"),
    "bt_tally": ("BQCount", "BTRoot"),
    "bt_detect": ("BTChange", "BTDifferent", "BNDistinct", "BTDivisor", "BFBy"),
}
CLASSES = ("BPSquare", "BFBy", "BNBase", "BNDistinct", "BNSeparate", "BWCover", "BZPair")
MARKS = ("BTMark", "BTShift", "BTChange", "BTDifferent")
GRID = ("BQPoint", "BQCount", "BQHit", "BXProduct")
ROOTS = ("BTRoot", "BTLabel")
INDEPENDENT = {
    "BTSpin": MARKS + GRID + CLASSES + ROOTS,
    "BTAction": MARKS + GRID + CLASSES + ROOTS + ("BTSpin",),
    "BTZero": MARKS + GRID + CLASSES + ROOTS + ("BTAction",),
    "BTLabel": MARKS + GRID + CLASSES + ("BTRoot",),
    "BTRoot": MARKS + GRID + CLASSES + ("BTSpin", "BTLabel"),
    "BTSample": MARKS + GRID + CLASSES + ROOTS,
    "BTMark": CLASSES + ROOTS + ("BTSpin", "BTAction", "BTZero", "BTSample"),
    "BTShift": CLASSES + ROOTS + ("BTSpin", "BTAction", "BTZero", "BTSample"),
    "BTChange": CLASSES + ROOTS + ("BJPoint", "BZDual"),
    "BTDifferent": CLASSES + ROOTS + ("BJPoint", "BZDual"),
    "bt_three": MARKS + GRID + CLASSES + ROOTS + ("BTSpin", "BTAction"),
    "bt_supply": MARKS + GRID + CLASSES + ROOTS,
    "bt_tally": MARKS + CLASSES + ("BXProduct", "bt_full"),
    "bt_full": MARKS + CLASSES + ("BTSpin", "BTAction", "BQCount", "bt_tally"),
    "bt_original": MARKS + GRID + ROOTS,
    "bt_companion": MARKS + GRID + ROOTS,
    "bt_detect": ("BWCover", "BZPair", "BNSeparate"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed reversal reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed reversal files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed reversal kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
