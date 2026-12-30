"""Compare two distinct marks with the very same retained prime grids.

--build [BMkModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "bsd-poles"))
import check_poles as supplier
from check_poles import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-remainders/marks"
SAVED = ROOT / "verification/bsd-remainders/marks"
PREFIX = "BMk"
ENTRY, MODEL, RESULT = (NS + n for n in ("bmk_return", "bmk_model", "BMkResult"))
LEDGER_KEY = "poles_summary_sha256"
BSD_LEDGER = "6e80f3a71465038cf4b39cae135250ebf7ae5b9c020b7ef0b8558c0fada15abc"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bmk_model": ("bmk_return", "polar_closed", "polar_recover"),
    "bmk_return": ("polar_select", "bmk_result", "bpo_result"),
    "bmk_result": ("bpo_result", "bmk_point", "bmk_compare", "bpo_free", "bu_example",
                   "bv_example", "bv_fit", "bv_forget"),
    "bmk_point": ("bmk_square", "bp_odd_one", "bhc_assoc"),
    "bmk_cells": ("bu_mask", "bv_reduce", "bq_grid", "bq_cell_unique", "bv_square", "bp_odd_one"),
    "bmk_take": ("ba_take", "bv_cut", "bv_hit"),
    "bmk_count": ("be_prime", "bo_more", "bp_swap"),
    "bmk_compare": ("bmk_cells", "bmk_take", "bu_count", "bv_first", "bo_repeat_data", "bmk_count"),
}
STATEMENTS = {
    "BMkResult": ("BPoResult", "BUPoint", "BUMask", "BUFree", "BUIndependent", "BVPick",
                  "BVInsert", "BUSpan", "BVOne", "BPoAt", "BVFit", "BUCoeff", "BODiv",
                  "BORepeat", "CountRead", "BVLeft", "BVCell", "CountPrime", "CountDvd",
                  COUNT, ROW, MUL, SUM),
    "bmk_point": ("BUPoint", "BPoAt", "CountPrime", MUL, SUM),
    "bmk_cells": ("BUMask", "CountPrime", "BVCell", "CountDvd", ROW, MUL, SUM),
    "bmk_take": ("BUPoint", "BVCell", "BVInsert", "CountRead", "BVLeft", MUL, SUM),
    "bmk_count": ("BUMask", "BUCount", "BUCoeff", "BODiv", "CountDvd", SUM),
    "bmk_compare": ("BUPoint", "BUMask", "CountPrime", "CountDvd", "BODiv", "BUCoeff",
                    "CountRead", "BVLeft", "BVCell", "BVInsert", "BVOne", ROW, SUM, MUL),
}
INDEPENDENT = {
    **{name: ("BUFree", "BVPick", "BUIndependent", "BOFades", "BOThin", "BUClaim", "BUBSD")
       for name in ("bmk_square", "bmk_point", "bmk_cells", "bmk_take", "bmk_count", "bmk_compare")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed poles reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed poles files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bmk_return", "bmk_model")}
DIRECT["bmk_return"] = ("polar_select", "bmk_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bmk_result without the bmk_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed poles kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bpo_result directly. Compare every inherited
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
