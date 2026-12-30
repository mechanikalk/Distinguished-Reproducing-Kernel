"""Audit the effect of repeated prime intersections.

--build [BRcModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-pole-growth"))
import check_pole_growth as supplier
from check_pole_growth import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prime-multiplicity"
PREFIX = "BRc"
ENTRY, MODEL, RESULT = (NS + n for n in ("brc_return", "brc_model", "BRcResult"))
LEDGER_KEY = "pole_growth_summary_sha256"
BSD_LEDGER = "be51c423114669ac4bc31c53c109926de566c297da4b54f7b2351db0027868eb"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "brc_gap": ("bmv_gap", "bv_join", "bce_after"),
    "brc_sub": ("count_euclid", "bhc_prime", "packet_commute"),
    "brc_avoids": ("bsp_avoid_mul",),
    "brc_induct": ("row_count_descent", "brc_data"),
    "brc_column": ("bfs_column", "cd_trans"),
    "brc_scan": ("be_scan", "be_scan_move"),
    "brc_pass": ("brc_scan", "be_scan_stride", "be_scan_outer"),
    "brc_walk": ("brc_column", "brc_pass", "bo_more"),
    "brc_total": ("brc_scan", "bsx_square"),
    "brc_corners": ("bv_pick", "bcu_count", "bpy_steps", "bpy_chain", "bcu_trace",
                    "brc_avoids", "brc_walk", "brc_total", "brc_power"),
    "brc_cost": ("be_diff", "be_stride", "be_factor"),
    "brc_repeat": ("brc_walk", "brc_total", "brc_cost"),
    "brc_fresh": ("bic_layer", "bsx_change", "brc_cost"),
    "brc_local": ("brc_induct", "brc_sub", "brc_repeat", "brc_twice", "brc_fresh"),
    "brc_scale": ("brc_local",),
    "brc_gain": ("brc_scale", "be_reduce"),
    "brc_length": ("brc_gain", "bic_ratio"),
    "brc_band": ("brc_gain", "brc_distinct", "bcv_first", "bic_supply"),
    "brc_single": ("brc_length", "brc_power", "bcv_first"),
    "brc_long": ("brc_length", "be_reduce"),
    "brc_back": ("bh_two", "be_order", "bds_harmonic_add"),
    "brc_ratio": ("bmo_mono",),
    "brc_shrink": ("brc_local", "brc_ratio", "brc_back"),
    "brc_change": ("brc_shrink", "brc_nonunit", "bic_parts", "be_add"),
    "brc_first": ("brc_change", "row_count_descent", "be_prefix"),
    "brc_improve": ("brc_start", "brc_change", "brc_earlier", "brc_long"),
    "brc_reverse": ("brc_first", "brc_improve", "be_after"),
    "brc_forward": ("brc_long", "brc_earlier", "brc_shrink", "brc_start", "bic_parts", "be_diff"),
    "brc_recover": ("brc_reverse", "brc_forward", "brc_power", "brc_window"),
    "brc_fixed": ("brc_reverse", "brc_forward", "bfs_thin", "brc_window"),
    "brc_result": ("bhw_result", "brc_gap", "brc_corners", "brc_scale", "brc_single",
                   "brc_band", "brc_fixed", "brc_recover", "brc_forward", "bfs_thin"),
    "brc_return": ("polar_select", "brc_result"),
    "brc_model": ("brc_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BRcGap": ("BUCoeff", "Box", SUM, MUL, "Within"),
    "BRcProduct": (ROW, SUM, "CountPrime", "CountDvd", MUL),
    "BRcWindow": ("BRcFour", MUL, "Within"),
    "BRcJoint": ("BCuCorners", "BCuTrace", "BPySteps", "BUCoeff", "BRcProduct",
                 "BORepeat", "BFsKeep", "BOTotal", "BKAt", SUM, MUL),
    "brc_corners": ("BUChain", "BRcJoint", "BRcGap", "BUMask"),
    "brc_walk": ("BEEq", "BKStride", "BORepeat", "BFsKeep", "BUCoeff"),
    "brc_total": ("BEEq", "BOTotal", "BKAt", SUM, MUL),
    "brc_local": ("BRcGap", "BRcProduct", "BUCoeff", "BENear", "BOTotal", "BEBox"),
    "brc_single": ("BRcGap", "CountPrime", "BORepeat", "BUCoeff", "BOTotal", "BEBox"),
    "brc_band": ("BRcGap", "BRcProduct", "BUCoeff", "BOTotal", "BEBox"),
    "BRcPick": ("BRcProduct", "BRcWindow", "CountDvd", "BUCoeff", "BFsKeep", "BORepeat", "BOTotal", "BEBox"),
    "BRcSome": ("BRcPick", "Within", COUNT),
    "brc_fixed": ("BOFades", "BUCoeff", "BRcProduct", "CountDvd", "BFsKeep", "BORepeat"),
    "brc_reverse": ("BRcSome", "BOThin", "BUCoeff", "BORepeat"),
    "brc_recover": ("BRcSome", "BOThin", "BUCoeff", "BORepeat"),
    "BRcResult": ("BHwResult", "BRcJoint", "BUChain", "BRcGap", "BRcProduct", "BUCoeff",
                  "BOFades", "BRcSome", "BRcWindow", "BEBox", "BOTotal", "BORepeat", "BUMask"),
}
NO_FADE = ("BOThin", "BOFades", "BUBSD")
NO_RANK = ("BUPoint", "BUFree", "BUIndependent", "BUChain", "BUSpan", "BUClosed")
INDEPENDENT = {
    **{n: NO_RANK + NO_FADE for n in ("BRcGap", "BRcProduct", "BRcWindow", "BRcPick", "BRcSome",
        "brc_gap", "brc_walk", "brc_total", "brc_local", "brc_band", "brc_single", "brc_change")},
    **{n: NO_RANK for n in ("brc_forward", "brc_recover", "brc_reverse", "brc_fixed")},
    **{n: NO_FADE for n in ("BRcJoint", "brc_corners")},
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed pole_growth reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed pole_growth files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("brc_return", "brc_model")}
DIRECT["brc_return"] = ("polar_select", "brc_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse brc_result without the brc_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed pole_growth kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bhw_result directly. Compare every inherited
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
