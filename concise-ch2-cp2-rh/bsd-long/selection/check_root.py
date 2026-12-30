"""Audit the two points on the same selected cubic.

--build [BRootModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "bsd-long"))
import check_long as supplier
from check_long import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-long/selection"
PREFIX = "BRoot"
ENTRY, MODEL, RESULT = (NS + n for n in ("broot_return", "broot_model", "BRootResult"))
LEDGER_KEY = "long_summary_sha256"
BSD_LEDGER = "4f6624acbaf7e409470409d60cde01d83af8c32b3fd892c13ac1ceda8620c370"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "broot_line": ("broot_blank", "bcu_anchor", "bcu_move"),
    "broot_stop": ("broot_line", "bu_live_move"),
    "broot_point": ("bs_neg_sq", "whole_neg", "zr_whole"),
    "broot_tally": ("ba_single",),
    "broot_pair": ("ba_two", "broot_tally", "broot_match", "bv_map"),
    "broot_one": ("bcu_insert", "bcu_empty", "blong_length"),
    "broot_each": ("broot_stop", "broot_one"),
    "broot_result": ("blong_result", "bpo_result", "bu_replace", "bp_whole_cube",
                     "broot_stop", "broot_point", "broot_pair", "broot_one", "broot_each", "bo_supply"),
    "broot_return": ("polar_select", "broot_result", "blong_result"),
    "broot_model": ("polar_closed", "polar_recover", "broot_return"),
}
STATEMENTS = {
    "broot_blank": ("BUPoint", ROW),
    "broot_line": ("BUPoint", "BULine", "BUMask", ROW),
    "broot_stop": ("BUPoint", "BUMask", "BUSpan", "BUFree", ROW),
    "broot_point": ("BUPoint", COUNT, SUM),
    "broot_tally": ("BARead", "BVTally", ROW),
    "broot_match": ("BVTally", "BLongAt"),
    "broot_pair": ("BUPoint", "BVOutside", "BVInsert", "BARead", "BVTally", "BLongAt", ROW),
    "broot_one": ("BUPoint", "BUMask", "BUCoeff", "BORepeat", "BVOutside", "BLongAt"),
    "broot_each": ("BUPoint", "BUMask", "BUFree", "BORepeat", "BUCoeff",
                   "BVOutside", "BVInsert", "BLongAt", "BOThin"),
    "BRootResult": ("BLongResult", "Whole", "BUMask", "BUPoint", "BUSpan", "BUFree",
                    "BSDCubic", "BUIndependent", "BVOutside", "BARead", "BVInsert",
                    "BVTally", "BLongAt", "BUCoeff", "BORepeat", "BOThin", ROW, SUM, MUL),
    "broot_result": ("BRootResult",),
    "broot_return": ("BRootResult",),
    "broot_model": ("BRootResult",),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUIndependent", "BUFree", "BOThin", "BOFades")
       for n in ("broot_blank", "broot_line", "broot_point", "broot_tally",
                 "broot_match", "broot_pair", "broot_one")},
    "broot_stop": CLAIMS + ("BUIndependent", "BOThin", "BOFades"),
    "broot_each": CLAIMS + ("BUIndependent", "BOFades"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed long reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed long files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("broot_return", "broot_model")}
DIRECT["broot_return"] = ("polar_select", "broot_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse broot_result without the broot_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed long kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls blong_result directly. Compare every inherited
    # declaration and proof except the previous return and model wrappers,
    # which only occur in the pinned supplier's own kernel.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    supplier.check_predecessors(pinned, statements)


if __name__ == "__main__":
    points.main(BRANCH)
