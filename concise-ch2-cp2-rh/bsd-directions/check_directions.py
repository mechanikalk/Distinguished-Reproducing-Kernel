"""Audit independent directions using the same checker as the point results.

--build [BNModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-reflect"))
import check_reflect as supplier
from check_reflect import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-directions"
SAVED = ROOT / "verification/bsd-directions"
PREFIX = "BN"
ENTRY, MODEL, RESULT = (NS + n for n in ("bn_return", "bn_model", "BNResult"))
LEDGER_KEY = "reflection_summary_sha256"
BSD_LEDGER = "378ac0d0aca6f939b3cc2a9f7e45d2a7bf559a00ca0ff7e00e0a596d03114893"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"


ROUTES = {
    "bn_return": ("polar_select", "bn_result", "br_result", "by_family", "bn_compare"),
    "bn_model": ("bn_return", "polar_closed", "polar_recover"),
    "bn_compare": ("bn_witness", "bn_family", "bi_law"),
    "bn_witness": ("bn_reduce", "bn_three", "bn_first", "bn_second", "bn_six"),
    "bn_reduce": ("bn_lift", "bn_separate", "bn_square"),
    "bn_three": ("bn_bounds", "bn_exclude", "bn_between", "bh_root", "bh_square_lt"),
    "bn_first": ("bn_change", "bn_negs", "bn_flip"),
    "bn_six": ("bn_expand",),
    "bn_separate": ("bn_closed", "bn_single", "bn_lift"),
    "bn_closed": ("bn_cross", "bn_third", "bn_line", "bn_residual", "bn_zero"),
    "bn_third": ("bn_polar", "bn_gap", "bp_slope", "bp_slope_contact", "bn_diagonal", "bp_line"),
    "bn_line": ("bn_value", "bn_change", "bn_form"),
    "bn_family": ("bn_offset", "bn_separate", "bn_areas", "bn_square"),
    "bn_areas": ("bn_read", "br_scan", "br_move", "br_pair"),
}
STATEMENTS = {
    "bn_return": ("BNResult",),
    "bn_model": ("BNResult",),
    "BNResult": ("BRResult", "BNCompare", "BYFamily", "BNFamily", CUBE),
    "BNCompare": ("BNBase", "BNSeparate", "BNPoints", "BNFamily", "BNAreas", "BHOne",
                  "HVSequence", "BSDOrderOne", "BIOrderTwo", CUBE, MUL, SUM),
    "BNFamily": ("BJPoint", "BNSeparate", "BNPoints", "BNDistinct", "BHOne", "HVSequence",
                 "BSDOrderOne", "BNAreas"),
    "BNSeparate": ("BJPoint", "BHClosed"),
    "BNPoints": ("BJPoint", "BNDistinct", SUM),
    "BNAreas": ("BNDistinct", "BNRead"),
    "BNRead": ("ZRational", "BRScan", SUM, MUL),
    "BNDistinct": ("BNBase", MUL),
    "BNBase": ("BNLift", "BPSquare"),
    "BNLaw": ("BPSquare", "ZRational", MUL),
    "BNSide": (SUM,),
    "bn_line": ("BPLineAt", "BJPoint", "BPContact", "BPSquare"),
    "bn_third": ("BJThird", "BPSquare", "BJPoint"),
    "bn_separate": ("BNLaw", "BNSeparate"),
    "bn_witness": ("BNSeparate", "BNBase", CUBE, SUM, MUL),
    "bn_areas": ("BNAreas", "BNPoints", "BSDOrderOne"),
}
MEASUREMENTS = ("BNRead", "BNAreas", "BRScan", "BMFit", "BJChange", "BSDOrderOne", "BIOrderTwo")
POINTS = ("BJPoint", "BJThird", "FibrePoint", "BYChord", "BHClosed", "BHOne", "BNSeparate", "BNPoints")
SQUARES = ("BNBase", "BNDistinct", "BNLift", "BPSquare", "BNLaw")
INDEPENDENT = {
    "BNSeparate": MEASUREMENTS + SQUARES + ("BNPoints", "BHOne", "BNSide"),
    "BNRead": POINTS + SQUARES + ("BSDOrderOne", "BIOrderTwo"),
    "BNAreas": POINTS + ("BSDOrderOne", "BIOrderTwo"),
    "BNDistinct": MEASUREMENTS + POINTS,
    "BNPoints": MEASUREMENTS + ("BNSeparate", "BHOne", "BHClosed", "BNSide"),
    "BNLaw": MEASUREMENTS + POINTS + ("BNBase", "BNLift"),
    "bn_lift": MEASUREMENTS + POINTS + ("BNBase",),
    "bn_line": MEASUREMENTS + ("BNBase", "BNLift", "BNSeparate", "bn_witness"),
    "bn_separate": MEASUREMENTS + ("BNBase", "bn_bounds", "bn_three", "bn_witness"),
    "bn_witness": MEASUREMENTS + ("BHOne", "bn_areas", "bn_compare", "br_result"),
    "bn_areas": ("bn_witness", "bn_separate", "bn_closed", "BIOrderTwo", "BNSeparate"),
    "bn_bounds": MEASUREMENTS + ("BNBase", "BNSeparate", "bn_first", "bn_second"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed reflection reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed reflection files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed reflection kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
