"""Audit signed totals on intersections of prime multiples.

--build [BIcModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-span-tests"))
import check_span as supplier
from check_span import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prime-intersection"
PREFIX = "BIc"
ENTRY, MODEL, RESULT = (NS + n for n in ("bic_return", "bic_model", "BIcResult"))
LEDGER_KEY = "span_summary_sha256"
BSD_LEDGER = "1cd6c237155fa52ab250db1651421a81b28da4044908af2c1d277c803e8e3302"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bic_start": ("bsx_cap", "bk_stride", "bk_total_prefix", "ba_triangle"),
    "bic_radius": ("count_add", "within_trans"),
    "bic_data": ("count_mul",),
    "bic_supply": ("bv_witness", "bv_join", "bic_data"),
    "bic_rise": ("bmo_pow", "bmo_mono", "bds_harmonic_add"),
    "bic_power": ("bic_rise", "bmo_pow", "be_order"),
    "bic_test": ("cd_decide", "cd_move"),
    "bic_stable": ("count_euclid", "cd_trans"),
    "bic_intersect": ("count_euclid", "cd_trans"),
    "bic_add": ("bic_intersect", "cd_decide"),
    "bic_same": ("bo_forward", "bo_layers", "bo_sum_iff"),
    "bic_sum": ("bfs_sum", "bic_same", "bpg_total_add"),
    "bic_layer": ("bfs_filter", "bic_stable", "bfs_column", "be_walk", "bic_add", "bic_sum"),
    "bic_delta": ("bsx_change", "be_stride", "be_diff", "be_reduce"),
    "bic_step": ("be_blank", "bic_layer", "bic_delta", "bo_supply"),
    "bic_unit": ("bo_exists", "bic_same", "bic_test"),
    "bic_scale": ("bic_unit", "bic_step", "bmo_pow", "be_order"),
    "bic_ratio": ("bic_rise", "be_order"),
    "bic_gain": ("bic_scale", "be_reduce", "be_more"),
    "bic_length": ("bic_ratio", "bic_gain", "bmo_pow"),
    "bic_band": ("bcv_first", "bic_start", "bic_power", "bic_supply", "bic_gain", "be_reduce"),
    "bic_parts": ("bfs_add", "bo_supply", "bic_sum"),
    "bic_all": ("bic_length", "be_reduce"),
    "bic_nonunit": ("factor_one", "count_mul"),
    "bic_hold": ("be_prefix", "bic_nonunit", "bic_parts", "bic_length", "be_reduce", "be_add"),
    "bic_bound": ("be_after", "bic_start", "bic_radius", "be_more"),
    "bic_tail": ("bcv_first", "bic_bound", "bic_all", "bic_parts", "be_diff"),
    "bic_recover": ("bic_tail", "bic_hold", "bic_supply", "bic_all", "bic_parts", "be_add"),
    "bic_avoids": ("bsp_avoid_mul", "factor_one"),
    "bic_corners": ("bcu_count", "bpy_steps", "bcu_loss_count", "bcu_trace", "bcu_balance",
                    "bic_layer", "bsx_change", "bpy_chain", "bv_witness"),
    "bic_balance": ("bu_count", "bcu_trace", "defect_assoc"),
    "bic_pair": ("bic_corners", "bv_join", "bic_supply", "bic_avoids", "bic_balance"),
    "bic_result": ("bsx_result", "bmv_gap", "bic_corners", "bic_pair", "bu_reading", "bo_replace",
                   "bic_scale", "bic_band", "bic_recover", "bic_tail"),
    "bic_return": ("polar_select", "bic_result", "bsx_result"),
    "bic_model": ("bic_return", "polar_closed", "polar_recover"),
}
BOUND = ("BORepeat", "BFsKeep", "BUCoeff", "BOTotal", "Within", "BEBox", "BMvGap")
STATEMENTS = {
    "BIcProduct": ("CountPrime", "CountDvd", SUM, MUL, ROW),
    "BIcRest": ("BIcProduct", "BFsKeep", "BUCoeff", "BORepeat", "BOTotal", "BEBox", "Within", "CountDvd"),
    "BIcJoint": ("BCuCorners", "BCuList", "BPySteps", "BCuGrid", "BCuTrace", "BUCoeff",
                 "BORepeat", "BFsKeep", "BOTotal", "BKAt", "CountDvd", SUM, POWER, MUL),
    "bic_start": ("BOData", "BCrSmall", "Within", "BOTotal", "BEBox"),
    "bic_radius": ("Within", "BOTotal", "BEBox"),
    "bic_data": ("BIcProduct", COUNT, ROW),
    "bic_test": ("BFsTest", "CountDvd", COUNT),
    "bic_supply": ("BIcProduct", COUNT, ROW),
    "bic_rise": (SUM, MUL, POWER, "Within"),
    "bic_power": (SUM, MUL, POWER, "Within"),
    "bic_stable": ("CountPrime", "CountDvd", "BFsStable"),
    "bic_intersect": ("CountPrime", "CountDvd", MUL),
    "bic_add": ("BFsKeep", "BSpCut", "CountDvd", SUM),
    "bic_same": ("BOAgree", "BORepeat", "BOTotal", ROW),
    "bic_sum": ("BORepeat", "BOTotal", SUM),
    "bic_layer": ("BUCoeff", "BORepeat", "BEFilter", "BFsKeep", "BOTotal", "CountDvd", SUM),
    "bic_delta": ("BOData", "BEFilter", "Within", "BOTotal", "BEBox", SUM, MUL),
    "bic_step": BOUND + ("CountPrime", "CountDvd"),
    "bic_unit": ("BORepeat", "BFsKeep", "BOTotal", ROW),
    "bic_scale": BOUND + ("BIcProduct", POWER, MUL),
    "bic_ratio": (SUM, MUL, "Within", POWER),
    "bic_gain": BOUND + ("BIcProduct", POWER, MUL),
    "bic_length": BOUND + ("BIcProduct", MUL),
    "bic_band": BOUND + ("BIcProduct", POWER, MUL, "BUMask"),
    "bic_parts": ("BORepeat", "BFsKeep", "CountDvd", "BOTotal", SUM),
    "bic_all": BOUND + ("BIcProduct",),
    "bic_nonunit": ("BIcProduct", ROW),
    "bic_hold": BOUND + ("BIcProduct", SUM, MUL),
    "bic_bound": ("BOThin", "BCrSmall", "BOTotal", "BEBox"),
    "bic_tail": BOUND + ("BIcProduct", "BUMask", "BOThin"),
    "bic_recover": ("BOThin", "BIcRest", "BUMask", "BMvGap", "BORepeat", "BUCoeff"),
    "bic_avoids": ("BIcProduct", "BSpAvoid"),
    "bic_corners": ("BVPick", "BMvGap", "BUMask", "BIcJoint"),
    "bic_balance": ("BCuGrid", "CountRead", "BVLeft", "BCuTrace", "BUCoeff", POWER, SUM),
    "bic_pair": ("BIcProduct", "BIcJoint", "BPySteps", "BVPick", "BCuCorners", "CountRead", "BVLeft",
                 "BCuTrace", "BUCoeff", "BORepeat", "BMvGap", POWER, SUM),
    "BIcResult": BOUND + ("BSxResult", "BIcJoint", "BIcProduct", "BIcRest", "BOFades",
                         "BCuTrace", "BVPick", "BPySteps", "BCuCorners", "CountRead", POWER),
    "bic_return": ("BIcResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member"),
    "bic_model": ("BIcResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member"),
}
NEITHER = ("BUIndependent", "BUFree", "BOThin", "BOFades", "BUClaim", "BUBSD")
INDEPENDENT = {
    **{name: NEITHER for name in (
        "BIcProduct", "BIcRest", "bic_start", "bic_radius", "bic_data", "bic_supply", "bic_rise", "bic_power",
        "bic_test", "bic_stable", "bic_intersect", "bic_add", "bic_same", "bic_sum", "bic_layer", "bic_delta",
        "bic_step", "bic_unit", "bic_scale", "bic_ratio", "bic_gain", "bic_length", "bic_band", "bic_parts",
        "bic_all", "bic_nonunit", "bic_hold", "bic_avoids", "bic_balance")},
    **{name: ("BUFree", "BUIndependent", "BOFades", "BUClaim", "BUBSD") for name in
       ("bic_bound", "bic_tail", "bic_recover")},
    **{name: ("BOThin", "BOFades", "BUClaim", "BUBSD") for name in
       ("BIcJoint", "bic_corners", "bic_pair")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed span reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed span files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bic_return", "bic_model")}
DIRECT["bic_return"] = ("polar_select", "bic_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bic_result without the bic_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed span kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bsx_result directly. Compare every inherited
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
