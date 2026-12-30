"""Audit the generation by lines using the same checker as the point results.

--build [BHModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-depth"))
import check_depth as supplier
from check_depth import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-height"
SAVED = ROOT / "verification/bsd-height"
PREFIX = "BH"
ENTRY, MODEL, RESULT = (NS + n for n in ("bh_return", "bh_model", "BHResult"))
LEDGER_KEY = "depth_summary_sha256"
BSD_LEDGER = "31f8409cf8c5bbe883ab07834c6ddcc4458d812077d1d703dc31371c9dd7f631"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM, AXIS = PROFILE + "IntrinsicSum", PROFILE + "OrbitPlane.Aligned"
MUL = NS.removesuffix("RH.") + "am_mul"

ROUTES = {
    "bh_return": ("polar_select", "bd_result", "bh_one", "bh_reach", "bd_law", "bd_roots", "bj_change"),
    "bh_model": ("bh_return", "polar_closed", "polar_recover"),
    "bh_size": ("bh_ratio", "bh_root", "bh_trace", "bp_filter", "bf_count_reduce"),
    "bh_slope": ("bh_trace", "bm_slope"),
    "bh_prepare": ("bh_slope", "bg_anchor"),
    "bh_under": ("bh_square_lt",),
    "bh_gap_lt": ("bh_under", "bh_triangle"),
    "bh_link": ("bhl_gap", "bhl_intercept", "bhl_whole", "bhl_square"),
    "bh_upper": ("bh_link", "bh_direct", "bh_prepare", "bh_gap_lt"),
    "bhc_common": ("bhc_three", "bhc_legs", "bhc_trace", "bhc_cross"),
    "bh_cancel": ("bhc_common", "bhc_parity", "bhc_coprime", "bf_count_cancel"),
    "bh_tangent": ("bg_distance", "bh_tangent_scale", "bh_tangent_clear"),
    "bh_lower": ("bh_cancel", "bh_base", "bh_even_bound", "bh_divisor"),
    "bh_source": ("bh_tangent", "bh_prepare", "bh_lower"),
    "bh_drop": ("bh_upper", "bh_source", "smaller_cancel"),
    "bh_descent": ("row_count_descent", "bh_drop", "bh_first", "bh_back", "bh_size"),
    "bh_reach": ("bh_descent",),
    "bh_all": ("bg_select", "bg_anchor", "bh_anchor"),
    "bh_one": ("bh_all", "bh_minimum"),
    "bh_result": ("bg_step", "bh_descent", "bp_infinite", "bh_minimum", "bh_all"),
}
STATEMENTS = {
    "bh_return": ("BHResult",),
    "bh_model": ("BHResult",),
    "BHClosed": ("BJPoint", "BJThird"),
    "BHReach": ("BHClosed",),
    "BHOne": ("BJPoint", "BHClosed", "BHReach", "IndexSum", "ZRational"),
    "BHResult": ("BDResult", "BHOne", "BGClosed", "BHReach", "BJTrace", "BDLaw",
                 "BDRoots", "BSDOrderOne", "BJGap", "HVSequence", "BSDCubic"),
    "BHSize": ("BHForm", SUM, MUL),
    "BHForm": ("CountCoprime", SUM, MUL),
    "BHNum": ("BHGap", MUL),
    "BHClear": ("Whole", "ZRational", SUM, MUL),
    "bh_size": ("BJPoint", "BJTrace", "BHSize"),
    "bh_cancel": ("BHForm", "BHNum", "CountDvd", MUL),
    "bh_upper": ("BHSize", "BHClear", "BGLink", "Smaller"),
    "bh_source": ("BHSize", "BHClear", "BGSource", "Within"),
    "bh_drop": ("BHSize", "BGSource", "BGLink", "Smaller"),
    "bh_descent": ("BGStep", "BHReach", "BJPoint", "BJTrace"),
    "bh_reach": ("BJTrace", "BHReach"),
    "bh_minimum": ("BHClosed", "BJPoint"),
    "bh_all": ("BHClosed", "BHReach", "BJPoint"),
}
UNRELATED = ("BHSize", "BHClear", "BHForm", "BHGap", "BJTrace", "BGStep", "BGSource",
             "BPFromContact", "BFExact", "BMRank", "BSDOrderOne", "BDLaw", "BJGap", "BPSquare")
INDEPENDENT = {
    "BHClosed": UNRELATED + ("BHReach", "BHOne"),
    "BHReach": UNRELATED + ("BHOne",),
    "BHOne": UNRELATED,
    "BHSize": ("BGStep", "BGLink", "BGSource", "BHReach", "BJTrace", "BJPoint", "BHOne"),
    "BHClear": ("BHForm", "BHReach", "BHSize", "BGStep", "BJTrace", "BJPoint"),
    "bh_upper": ("bh_lower", "bh_tangent", "bh_source", "bh_reach", "BHOne"),
    "bh_source": ("bh_link", "bh_upper", "bh_reach", "BHOne"),
    "bh_minimum": ("BHReach", "BHSize", "BHOne", "BGStep"),
    "bh_descent": ("BHOne", "BSDOrderOne", "BMRank", "BDLaw", "bh_minimum"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed central depth reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed central depth files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed central depth kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
