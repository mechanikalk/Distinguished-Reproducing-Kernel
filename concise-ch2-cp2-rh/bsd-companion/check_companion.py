"""Audit the companion using the same checker as the point results.

--build [BZModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-twists"))
import check_twists as supplier
from check_twists import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-companion"
SAVED = ROOT / "verification/bsd-companion"
PREFIX = "BZ"
ENTRY, MODEL, RESULT = (NS + n for n in ("bz_return", "bz_model", "BZResult"))
LEDGER_KEY = "twists_summary_sha256"
BSD_LEDGER = "322c5085fdbb66348a17dc082baa247b11524a6e88b0f34f91afc766de678e1f"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"


ROUTES = {
    "bz_return": ("polar_select", "bz_result", "by_result", "bh_one", "by_example", "bq_exchange"),
    "bz_model": ("bz_return", "polar_closed", "polar_recover"),
    "bz_result": ("bz_law", "bz_extra", "bz_change", "bsd_points"),
    "bz_law": ("bz_image", "by_turn", "bz_classes", "bz_even"),
    "bz_image": ("bz_forward", "bz_back", "bz_lift"),
    "bz_forward": ("bz_units", "bz_product", "bz_trace", "bz_transfer", "by_slope", "bp_read"),
    "bz_back": ("bz_units", "bz_transfer", "bz_trace", "bp_separate", "by_meet"),
    "bz_product": ("bp_root", "bp_rotate", "bp_anchor_column", "bsd_rational"),
    "bz_trace": ("bp_root", "bp_grid", "bp_anchor_column", "hj_trace"),
    "bz_lift": ("bz_delta", "bz_halves", "bp_div", "bp_square_gap"),
    "bz_count": ("bf_count_divisor", "bf_count_reduce", "bf_count_return", "bf_count_common"),
    "bz_classes": ("bz_count", "bz_odd", "bz_negative", "count_euclid"),
    "bz_negative": ("bp_square_distance", "bp_square_gap"),
    "bz_odd": ("bp_square_distance", "bh_root", "bhc_square", "bhc_unscale"),
    "bz_even": ("bz_classes", "bp_odd_one"),
    "bz_change": ("bz_rescale", "bz_scale", "bp_div"),
}
STATEMENTS = {
    "bz_return": ("BZResult",),
    "bz_model": ("BZResult",),
    "BZResult": ("BYResult", "BYFamily", "BZLaw", "BYExample", "BHOne", "BZPair", "BZDual",
                 "BZClass", "BPSquare", "BFBy", "HVSequence", "BSDOrderOne", "BQExchange", "BMFit", CUBE),
    "BZLaw": ("BZPair", "BZDual", "BPSquare", "BZClass", "CountDvd", "CountPrime", "BFBy", "BYChord"),
    "BZPair": ("BYChord", MUL, SUM),
    "BZLift": ("ZRational", MUL, SUM),
    "BZDual": ("ZRational", "BZDelta", MUL, SUM),
    "BZDelta": (MUL, SUM),
    "BZClass": ("BZDual", "BFBy", SUM),
    "bz_product": ("BPTrace", MUL, SUM),
    "bz_trace": ("BPTrace", MUL, SUM),
    "bz_lift": ("BZLift", "BZDual", "BPSquare"),
    "bz_image": ("BZPair", "BZDual", "BPSquare"),
    "bz_extra": ("BZDual", "BPSquare"),
    "bz_classes": ("BZDual", "BFBy", "CountDvd", "CountPrime"),
    "bz_change": ("BZClass", "ZRational", MUL),
}
OBSERVATIONS = ("BPTrace", "BMFit", "BSDOrderOne", "BQExchange", "BQCount", "BXProduct", "BHReach")
DISTANCES = ("BZLift", "BZPair", "BYChord", "BJPoint")
INDEPENDENT = {
    "BZPair": OBSERVATIONS + ("BZDual", "BZDelta", "BZLift", "BPSquare", "BZClass"),
    "BZLift": OBSERVATIONS + ("BZDual", "BZDelta", "BZPair", "BYChord", "BZClass", "BPSquare"),
    "BZDual": OBSERVATIONS + DISTANCES + ("BPSquare", "BFBy", "BZClass"),
    "BZClass": OBSERVATIONS + DISTANCES + ("CountDvd", "CountPrime", "bz_extra", "bz_even"),
    "bz_trace": DISTANCES + ("BZDual", "bz_product", "bz_lift"),
    "bz_product": DISTANCES + ("BZDual", "bz_trace", "bz_lift"),
    "bz_forward": ("bz_back", "bz_lift", "BZDual", "by_turn", "BYExample"),
    "bz_back": ("bz_forward", "bz_product", "bz_lift", "BZDual", "by_turn", "BYExample"),
    "bz_lift": OBSERVATIONS + ("BZPair", "BYChord", "BJPoint", "BZClass", "bz_extra"),
    "bz_extra": OBSERVATIONS + DISTANCES + ("BZClass", "bz_classes", "bz_even"),
    "bz_classes": OBSERVATIONS + DISTANCES + ("bz_extra", "BZClass", "bz_even", "bz_change"),
    "bz_change": OBSERVATIONS + DISTANCES + ("bz_extra", "bz_classes", "bz_even"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed twists reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed twists files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed twists kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
