"""Audit the rational tangent sources using the same checker as the point results.

--build [BGModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-lines"))
import check_lines as lines
from check_lines import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-sources"
SAVED = ROOT / "verification/bsd-sources"
PREFIX = "BG"
ENTRY, MODEL, RESULT = (NS + n for n in ("bg_return", "bg_model", "BGResult"))
LEDGER_KEY = "lines_summary_sha256"
BSD_LEDGER = "5fb201c1f65607ca6c6514b8ea03b39db26caecfb6c16a1e082302e8496325e8"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM, AXIS = PROFILE + "IntrinsicSum", PROFILE + "OrbitPlane.Aligned"
MUL = NS.removesuffix("RH.") + "am_mul"

ROUTES = {
    "bg_return": ("polar_select", "bj_result", "bg_exact", "bg_step", "bg_one", "bg_gap",
                  "bg_single", "bg_cover", "bg_visit", "bp_infinite"),
    "bg_model": ("bg_return", "polar_closed", "polar_recover"),
    "bg_rate": ("bp_double", "bc_ratio", "bc_factor", "bc_step"),
    "bg_anchor": ("bp_anchor", "bg_sum", "bp_swap", "bp_separate"),
    "bg_exchange": ("bg_reverse", "bg_move", "bg_reflect", "bg_distance", "bg_flip",
                    "bg_swap", "bg_tangent"),
    "bg_only": ("bg_unique", "bg_sign", "bg_pairs", "bg_anchor"),
    "bg_exact": ("bg_order", "bg_only", "bg_both", "bg_vertical", "bg_exchange", "bg_select",
                 "bg_filter", "bg_trace_move", "bg_source"),
    "bg_link": ("bj_bits", "bp_secant", "bp_swap"),
    "bg_step": ("bg_link", "bg_exact", "bg_third", "bg_rows", "bg_replace"),
    "bg_cover": ("bg_rows", "bj_reference", "bg_original", "bg_select"),
    "bg_visit": ("bp_contact_live", "bp_slope_contact", "bp_rational_line"),
    "bg_one": ("bg_test", "bg_yes", "bg_reference", "bg_replace", "bg_link"),
}
STATEMENTS = {
    "bg_return": ("BGResult",),
    "bg_model": ("BGResult",),
    "BGSource": ("BJPoint", "BPContact", SUM, MUL),
    "BGPair": ("BJPoint", "BJThird", SUM, MUL, "ZRational"),
    "BGDistance": ("ZRational", SUM, MUL),
    "BGBoth": ("BGSource", "BJPoint", SUM),
    "BGExact": ("BGPair", "BGBoth", "BGDistance", "BGSource", "BJTrace", "BPSquare", "BJPoint"),
    "BGLink": ("BJThird", "BPLineAt", "BPThird", "ZRational"),
    "BGClosed": ("BJPoint", "BJThird"),
    "BGStep": ("BGLink", "BGExact", "BGSource", "BJTrace", "BGClosed", "BJPoint"),
    "BGRule": ("BJPoint", "BJThird"),
    "BGOne": ("BJPoint", "BPFromContact", "BGRule"),
    "BGResult": ("BJResult", "BJTrace", "BJGap", "BGExact", "BGClosed", "BGStep", "BGOne",
                 "BPFromContact", "BSDCubic", "BPTrace", "HVSequence", "BSDOrderOne", AXIS),
}
INDEPENDENT = {
    "BGSource": ("BPFromContact", "BGPair", "BGExact", "BGDistance", "BPSquare", "BJTrace",
                 "BFEven", "BPTrace", "BJGap", "BGClosed", "BSRelated"),
    "BGPair": ("BGSource", "BPFromContact", "BGDistance", "BPSquare", "BJTrace", "BFEven"),
    "BGDistance": ("BJPoint", "BGPair", "BPContact", "BGSource", "BJTrace", "BPSquare"),
    "BGExact": ("BPFromContact", "BGStep", "BGClosed", "BJRule", "BGRule", "BFEven"),
    "BGLink": ("BJTrace", "BFEven", "BGSource", "BPFromContact", "BGExact", "BGStep"),
    "BGClosed": ("BPFromContact", "BGStep", "BJRule", "BGRule", "BFEven", "BJTrace", "BGOne",
                 "BJGap", "BGSource", "BPVisit"),
    "BGRule": ("BPFromContact", "BJTrace", "BFEven", "BGSource", "BGOne", "BGExact", "BJGap",
               "BJRule", "BPSquare", "BPTrace", "BGClosed", "BSRelated"),
    "BGOne": ("BJTrace", "BFEven", "BGSource", "BGExact", "BGStep", "BJGap", "BJRule",
              "BSDOrderOne", "BPSquare", "BPTrace", "BGClosed"),
    "bg_exchange": ("BGExact", "BGOne", "BJTrace", "BFEven", "BJRule", "bg_unique"),
    "bg_only": ("BGExact", "BGOne", "BJTrace", "BFEven", "BJRule", "bg_exchange"),
    "bg_visit": ("BGExact", "BGStep", "BGOne", "BPInfinite", "BJTrace", "BJGap"),
    "bg_one": ("bj_control", "BGClosed", "BGStep", "BJGap", "BSDOrderOne"),
}


def summary():
    raw = (lines.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed line reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=lines)
    require(fingerprints(sources) == summary()["sources"], "Changed line sources")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((lines.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed line kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    lines.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
