"""Audit recovery from prime intersections.

--build [BJtModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prime-intersection"))
import check_intersection as supplier
from check_intersection import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prime-recovery"
PREFIX = "BJt"
ENTRY, MODEL, RESULT = (NS + n for n in ("bjt_return", "bjt_model", "BJtResult"))
LEDGER_KEY = "intersection_summary_sha256"
BSD_LEDGER = "4e7c7f9f4bcc128402463fd0335142e8dbfc877b2a1b65a5ad0c0bcdd12f345a"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bjt_scale": ("whole_mul", "whole_real"),
    "bjt_supply": ("bjt_scale", "bk_stride", "bpo_diff"),
    "bjt_sum": ("bjt_scale", "bk_stride"),
    "bjt_column": ("bu_law", "bic_stable", "be_column_box", "be_column_multiple"),
    "bjt_shift": ("cd_trans", "whole_real"),
    "bjt_stable": ("bic_stable", "bhc_assoc"),
    "bjt_first": ("bjt_column", "bjt_shift", "bic_stable"),
    "bjt_twice": ("whole_square", "bq_box_mul", "count_bound_antisymm"),
    "bjt_unit": ("bjt_twice", "whole_mul", "whole_neg"),
    "bjt_square": ("bjt_column", "bjt_unit", "bjt_twice", "bjt_stable", "bjt_shift"),
    "bjt_cases": ("bds_bound", "bds_box", "be_neg"),
    "bjt_cost": ("be_mono", "within_trans"),
    "bjt_choose": ("bu_mask", "bu_reading", "bjt_cases", "bjt_cost", "bjt_first", "bjt_square"),
    "bjt_pass": ("bjt_sum", "be_scan_stride", "bsl_pass", "bpg_div_add"),
    "bjt_total": ("bjt_sum", "bsl_total", "bpg_total_add"),
    "bjt_walk": ("bjt_pass", "bo_repeat_data"),
    "bjt_pull": ("bds_bound", "be_drop", "be_pos"),
    "bjt_reverse": ("bjt_pull", "be_stride", "be_earlier", "be_prefix", "row_count_descent"),
    "bjt_forward": ("bjt_total", "be_diff", "be_reduce"),
    "bjt_test": ("bjt_walk", "bjt_reverse", "bjt_total", "bjt_forward", "bsl_copy"),
    "bjt_unique": ("cd_antisymm",),
    "bjt_one": ("cd_self", "factor_one"),
    "bjt_below": ("cd_mul", "count_mul"),
    "bjt_fresh": ("bjt_below", "count_euclid", "cd_trans"),
    "bjt_join": ("bic_intersect",),
    "bjt_join_square": ("count_euclid", "packet_commute"),
    "bjt_more": ("bjt_fresh", "bjt_join", "bjt_join_square", "count_euclid"),
    "bjt_lift": ("be_scan_stride", "bsl_pass"),
    "bjt_prefix": ("bjt_total", "be_stride", "be_diff"),
    "bjt_step": ("bjt_prefix", "bjt_walk", "bjt_lift", "bic_same", "be_stride", "be_reduce"),
    "bjt_empty": ("bic_unit", "bo_replace"),
    "bjt_induct": ("bjt_empty", "bjt_one", "bjt_fresh", "bjt_choose", "bjt_more", "bjt_supply",
                   "bjt_test", "bsl_copy", "bjt_step", "be_order"),
    "bjt_fixed": ("bjt_induct", "bjt_unique", "cd_move", "bic_same", "bo_replace"),
    "bjt_band": ("bic_start", "bcv_first", "bic_power", "bic_supply", "bjt_induct", "bjt_fixed", "be_reduce"),
    "bjt_pair": ("bu_advance", "bu_interval", "bv_pick", "bcu_count", "bcu_double", "bcu_loss_count",
                 "bcu_balance", "bic_balance", "bsg_meet", "bpy_reach", "bpy_step", "bv_join",
                 "bic_supply", "bic_avoids", "bjt_induct", "bjt_traces"),
    "bjt_result": ("bic_result", "bmv_gap", "bjt_pair", "bjt_band", "bjt_induct", "bjt_fixed",
                   "bjt_unique", "bjt_below"),
    "bjt_return": ("polar_select", "bjt_result", "bic_result"),
    "bjt_model": ("bjt_return", "polar_closed", "polar_recover"),
}
CUT = ("BFsKeep", "CountDvd", "BUCoeff", "CountPrime", "BKStride")
BOTH = ("BJtMeet", "BJtEstimate", "BIcProduct", "BOFades", "BUCoeff", "BFsKeep", "BMvGap", "BUMask")
PAIR = BOTH + ("BCuCorners", "BCuTrace", "BUFree", "BUIndependent", "BUPoint", "BUSpan",
               "BVInsert", "BVPick", "BCuDouble", "BPyStep", "BSgMeet", "BORepeat", "BODiv",
               "CountRead", "BVLeft", POWER)
PREFIX_TEST = ("BEBox", "BORepeat", "BOTotal", "BFsKeep", "Within", "CountDvd", POWER, MUL)
STATEMENTS = {
    "BJtLaw": (COUNT, ROW, MUL, SUM, "BKStride"),
    "BJtCovers": ("CountDvd", "CountPrime", "Box", ROW, MUL),
    "BJtMeet": ("BJtCovers", COUNT, ROW, "CountDvd"),
    "BJtFactor": (ROW, MUL, "Box"),
    "BJtEstimate": PREFIX_TEST,
    "bjt_column": CUT,
    "bjt_first": CUT + ("BJtLaw",),
    "bjt_square": CUT + ("BJtLaw", "Box", SUM, MUL),
    "bjt_choose": CUT + ("BJtLaw", "BJtFactor", "BMvGap", "BUMask", "Within", MUL),
    "bjt_supply": ("BOData", "CountPrime", "BJtLaw"),
    "bjt_pass": ("BOData", "BODiv", "BJtLaw"),
    "bjt_total": ("BJtLaw", "BOTotal", "BKAt", MUL, SUM),
    "bjt_walk": ("BJtLaw", "BORepeat"),
    "bjt_reverse": ("BOTotal", "BKAt", "BOThin", "Box", "CountPrime", MUL, SUM),
    "bjt_test": ("BJtLaw", "CountPrime", "Box", "BOFades", ROW),
    "bjt_unique": ("BJtMeet", ROW),
    "bjt_below": ("BJtMeet", "CountDvd", MUL),
    "bjt_more": ("BJtMeet", "BJtFactor", "CountPrime", MUL),
    "bjt_step": ("BORepeat", "BKStride", "BJtLaw", "BEBox", "Within", "BOTotal", MUL),
    "bjt_induct": BOTH,
    "bjt_fixed": BOTH,
    "bjt_band": PREFIX_TEST + ("BJtMeet", "BIcProduct", "BUCoeff", "BUMask", "BMvGap"),
    "bjt_traces": ("BJtMeet", "CountPrime", "CountDvd"),
    "bjt_pair": PAIR,
    "BJtResult": PAIR + PREFIX_TEST + ("BIcResult",),
    "bjt_return": ("BJtResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member"),
    "bjt_model": ("BJtResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member"),
}
NO_RANK = ("BUFree", "BUIndependent", "BUClaim", "BUBSD")
NEITHER = NO_RANK + ("BOThin", "BOFades")
INDEPENDENT = {
    **{n: NEITHER for n in (
        "BJtLaw", "BJtCovers", "BJtMeet", "BJtFactor", "BJtEstimate", "bjt_column", "bjt_square",
        "bjt_first", "bjt_choose", "bjt_total", "bjt_walk", "bjt_unique", "bjt_below", "bjt_fresh",
        "bjt_more", "bjt_step", "bjt_traces")},
    **{n: NO_RANK for n in ("bjt_reverse", "bjt_test", "bjt_induct", "bjt_fixed", "bjt_band")},
    "bjt_pair": ("BUClaim", "BUBSD"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed intersection reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed intersection files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bjt_return", "bjt_model")}
DIRECT["bjt_return"] = ("polar_select", "bjt_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bjt_result without the bjt_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed intersection kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bic_result directly. Compare every inherited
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
