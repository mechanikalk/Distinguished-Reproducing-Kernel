"""Audit the reversed chord and local counts using the same checker as the point results.

--build [BWModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-directions"))
import check_directions as supplier
from check_directions import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-reversal"
SAVED = ROOT / "verification/bsd-reversal"
PREFIX = "BW"
ENTRY, MODEL, RESULT = (NS + n for n in ("bw_return", "bw_model", "BWResult"))
LEDGER_KEY = "directions_summary_sha256"
BSD_LEDGER = "d3839c189061916f80990233fe6142060d54a3da9fef7d4fcd9c5cbb0fe37093"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"


ROUTES = {
    "bw_return": ("polar_select", "bw_result", "bn_result", "bw_arithmetic", "bw_triple", "bw_remainders"),
    "bw_model": ("bw_return", "polar_closed", "polar_recover"),
    "bw_arithmetic": ("bw_step", "bw_visit", "bw_left", "bw_right", "bw_start", "bw_cycle"),
    "bw_triple": ("bw_cover", "bw_product", "bn_third", "bw_left"),
    "bw_cycle": ("bw_track", "bw_turn", "bw_again", "br_tangent", "bw_unique"),
    "bw_track": ("bz_forward", "bz_trace", "bz_product", "bz_transfer"),
    "bw_turn": ("bw_square", "bw_intercept"),
    "bw_step": ("bw_live", "bw_cycle"),
    "bw_observe": ("bw_partner", "bw_roots"),
    "bw_complete": ("bw_distances", "bw_partner"),
    "bw_left": ("bw_from", "bw_base"),
    "bw_right": ("bw_opposite", "bw_base", "bw_observe"),
    "bw_reverse": ("bw_image", "bz_lift", "bw_twice"),
    "bw_image": ("bw_complete", "bw_observe"),
    "bw_twice": ("bw_dual", "bw_measure", "bn_change"),
    "bw_remainders": ("bw_coefficient", "bw_scaled", "bw_local", "bw_two"),
    "bw_scaled": ("bw_transfer", "bw_scale", "bw_divide", "bw_measure"),
    "bw_local": ("bw_transfer", "bw_odd", "bw_cancel", "bw_measure"),
    "bw_two": ("bw_blank", "bw_measure"),
    "bw_coefficient": ("bw_rule", "bw_count", "bw_hit", "bw_read", "bw_local"),
}
STATEMENTS = {
    "bw_return": ("BWResult",),
    "bw_model": ("BWResult",),
    "BWResult": ("BNResult", "BNFamily", "BZLaw", "BYCounts", "BWArithmetic",
                 "BWTriple", "BWRemainders", SUM, MUL, CUBE),
    "BWArithmetic": ("BZDual", "BJPoint", "BPSquare", "BWImage", "BWChord", "BNBase",
                     "BZPair", "BWFirst", "BWAgain", "BWFrom", "BWStep", "BJThird",
                     "BWVisit", "BRVisit"),
    "BWTriple": ("BWThree", "BNBase", "BWCover", "BNDistinct", "BNSeparate", "BJThird"),
    "BWThree": ("BWCover",),
    "BWCover": ("BWFrom", "BJPoint", MUL),
    "BWChord": ("BZDual", SUM, MUL),
    "BWFirst": ("BYChord", SUM, MUL),
    "BWFrom": ("BWImage", SUM, MUL),
    "BWAgain": ("BWChord", SUM, MUL),
    "BWStep": ("BWFirst", "BWAgain"),
    "BWVisit": ("BWStep", "BJPoint"),
    "bw_cycle": ("BWFirst", "BWAgain", "BJThird", "BJPoint"),
    "bw_reverse": ("BPSquare", "BWImage", "BJPoint"),
    "bw_left": ("BNBase", "BWFrom"),
    "bw_right": ("BNBase", "BZPair"),
    "BWRemainders": ("BWMod", "BQPoint", "BWCount", "BQCount", "BWHit", "BQHit",
                     "BWRule", "BXRule", "BXProduct"),
    "BWMod": ("BZDelta", SUM, MUL),
    "BWHit": ("BQCell", "BWMod"),
    "BWCount": ("BWHit", SUM, MUL),
    "BWRule": ("BWCount", SUM, MUL),
    "bw_scaled": ("BWMod", "BQPoint"),
    "bw_coefficient": ("BXProduct", "BWRule"),
}
CONTACT = ("BPContact", "BJThird", "BRVisit", "BRRun", "BPFromContact")
CLASSES = ("BNBase", "BPSquare", "BNLaw", "BNPoints")
OLD_COUNTS = ("BQHit", "BQPoint", "BQCount", "BQCritical", "BXProduct", "BXRule")
CHORDS = ("BWFirst", "BWChord", "BWStep", "BZPair", "BYChord", "BWFrom", "BWImage")
INDEPENDENT = {
    "BWChord": CONTACT + CLASSES + OLD_COUNTS + ("BZLift", "BJPoint", "BYChord", "BWFirst"),
    "BWFirst": CONTACT + CLASSES + OLD_COUNTS + ("BWChord", "BZDual", "BZLift"),
    "BWStep": CONTACT + CLASSES + OLD_COUNTS,
    "BWVisit": CONTACT + CLASSES + OLD_COUNTS,
    "BWThree": CONTACT + CLASSES + OLD_COUNTS + ("BNSeparate", "BNDistinct"),
    "bw_product": OLD_COUNTS + CHORDS + ("BWCover", "BNDistinct", "BNSeparate"),
    "BWFrom": CONTACT + CLASSES + OLD_COUNTS + ("BJPoint", "BWStep"),
    "BWMod": CONTACT + CLASSES + OLD_COUNTS + CHORDS + ("BZDual", "BJPoint", "FibrePoint"),
    "BWRule": CONTACT + CLASSES + OLD_COUNTS + CHORDS + ("BZDual", "BJPoint", "FibrePoint"),
    "bw_measure": CONTACT + CLASSES + OLD_COUNTS + CHORDS + ("BZDual", "BJPoint", "FibrePoint"),
    "bw_twice": CONTACT + CLASSES + OLD_COUNTS + CHORDS,
    "bw_observe": CONTACT + CLASSES + OLD_COUNTS + ("BZLift", "BWImage", "BWFirst"),
    "bw_local": CONTACT + CHORDS + ("bw_twice", "bw_cycle", "BWRule", "BXProduct"),
    "bw_scaled": CONTACT + CHORDS + ("bw_twice", "bw_cycle", "bw_odd", "bw_cancel"),
    "bw_turn": CLASSES + OLD_COUNTS + ("BWStep", "BWVisit", "bw_twice"),
    "bw_cycle": OLD_COUNTS + ("bw_reverse", "bw_twice", "BWImage", "bw_visit"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed directions reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed directions files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed directions kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
