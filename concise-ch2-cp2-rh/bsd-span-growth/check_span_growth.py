"""Audit the signed growth and span comparisons.

--build [BSrModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-square-return"))
import check_square_return as supplier
from check_square_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-span-growth"
PREFIX = "BSr"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsr_return", "bsr_model", "BSrResult"))
LEDGER_KEY = "square_return_summary_sha256"
BSD_LEDGER = "cab7c456f342d27613a521ba3f0b6915f685935f73dc522b1ea5d35a5ef1f449"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bsr_period": ("count_prime_factor", "bo_next", "bmo_hits", "bge_scan"),
    "bsr_join": ("bcu_index", "bcu_insert"),
    "bsr_copy": ("bcu_lift", "bcu_reverse", "bcu_span"),
    "bsr_partition": ("bu_nested",),
    "bsr_grow": ("bsr_partition", "bsr_copy", "bsr_join", "bsr_some", "bpo_insert"),
    "bsr_trim": ("bqh_back", "bv_insert"),
    "bsr_restrict": ("bsr_exclude", "bsr_copy", "bsr_join", "bsr_partition"),
    "bsr_nest": ("bsr_restrict", "bsr_trim"),
    "bsr_union": ("bsr_join",),
    "bsr_same_length": ("bcu_loss_count", "bv_witness", "ba_single", "bu_count"),
    "bsr_size": ("bsr_union", "bsr_same_length"),
    "bsr_poles": ("bsim_closed", "bpo_move"),
    "bsr_drop": ("bu_nested",),
    "bsr_count": ("bsr_size", "bsr_drop", "bu_more"),
    "bsr_build": ("bsr_poles", "bsim_meet", "bsr_grow", "bsr_nest", "bu_replace", "bsr_count"),
    "bsr_grid": ("bcu_loss_count", "bv_join", "bu_count"),
    "bsr_read": ("bsr_count", "bsr_grid", "bv_witness", "ba_single", "bu_count"),
    "bsr_measure": ("bsr_build", "bsr_grid", "bsr_count"),
    "bsr_unscale": ("bsl_scale", "bge_residual"),
    "bsr_step": ("bsr_unscale", "bge_scale", "bge_rigid"),
    "bsr_rate": ("bsr_step", "bge_power", "bge_supply", "bo_more"),
    "bsr_ratio": ("bmo_order", "read_no_back"),
    "bsr_exact": ("bsr_rate", "bsr_ratio", "bge_rigid", "bge_pair"),
    "bsr_shift": ("bsr_step", "bsr_unscale", "bge_rigid", "bge_scale"),
    "bsr_joint": ("bsr_shift", "bsr_exact", "bge_layer", "bge_supply"),
    "bsr_decide": ("bsr_read", "bsr_joint"),
    "bsr_match": ("bsr_measure", "bsr_decide", "bu_index"),
    "bsr_single": ("bsr_grow", "bsr_nest", "bsr_grid", "bsim_meet", "bu_replace"),
    "bsr_flat": ("bsr_single", "bsr_joint", "bmo_mono", "bmo_pow"),
    "bsr_three": ("cd_trans", "whole_square", "bp_whole_cube"),
    "bsr_unit": ("bsr_three", "bsr_period", "bop_density", "bge_omit", "bge_unit", "bfs_step"),
    "bsr_fixed": ("bsr_unit", "bsr_match", "bsr_rate", "bge_layer"),
    "bsr_result": ("bsq_result", "bsr_fixed", "bsr_flat", "bsr_period", "bge_supply", "bsr_measure", "bsr_read", "bsr_decide", "bsr_match"),
    "bsr_return": ("polar_select", "bsr_result"),
    "bsr_model": ("bsr_return", "polar_closed"),
}
RECORD = ("BSrResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
SCAN = ("BOScan", "BSpRough", "BAOnes")
READ = SCAN + ("BUMask", "BUCoeff", "BORepeat", "BFsInside", "BGeRead")
STATEMENTS = {
    "BSrClass": ("BUSpan",),
    "BSrBlocks": ("BCuList", "BSrClass"),
    "BSrLevel": ("BCuSide", "BPoOrder", "BSrBlocks", "BSrPoles", "BUSpan", "BVList", "BCuList", SUM, ROW),
    "BSrWalk": ("BSrLevel", "BULive", "BUSpan", SUM, ROW),
    "BSrPoles": ("BPoAt", "BULive", "CountPrime", "CountDvd"),
    "BSrGrid": ("BARead", "BUCount", "BVOutside", SUM),
    "BSrMeasure": ("BSrWalk", "BSrGrid", SUM, MUL),
    "bsr_grow": ("BCuList", "BCuSide", "BPoOrder", "BSrBlocks", "BUFree", "BUSpan", "BVList", ROW),
    "bsr_restrict": ("BCuList", "BCuSide", "BSrBlocks", "BPoOrder", "BVList"),
    "bsr_size": ("BCuList", "BPoOrder", "BSrBlocks", "BVList", SUM, MUL),
    "bsr_drop": ("BSrLevel", "BUSpan"),
    "bsr_count": ("BSrWalk", "BUChain", "BCuList", "BSrPoles", SUM, POWER),
    "bsr_build": ("BUChain", "BSrWalk", "BUMask", "Within"),
    "bsr_period": SCAN + ("Smaller", COUNT, SUM),
    "bsr_rate": READ + (POWER, MUL),
    "bsr_exact": READ + ("Smaller", POWER, MUL, ROW),
    "bsr_joint": READ + ("Smaller", POWER, MUL, "BOFades", ROW, SUM),
    "bsr_read": ("BSrWalk", "BSrGrid", "BUChain", POWER),
    "bsr_measure": ("BUChain", "BSrMeasure", "BUMask", "Within"),
    "bsr_decide": READ + ("BSrMeasure", "BUChain", "BOFades", ROW, SUM),
    "bsr_match": READ + ("BSrMeasure", "BUIndependent", "BOFades", SUM),
    "bsr_single": ("BUFree", "BSrPoles", "BUSpan", "BSrGrid", "BCuList", "Within"),
    "bsr_flat": READ + ("BSrPoles", "BUSpan", "BUFree", "BSrGrid", "BCuList", POWER, MUL),
    "bsr_three": ("BUMask", "CountDvd", SUM),
    "bsr_unit": SCAN + ("BUMask", "BGeRead", "BUCoeff", SUM),
    "bsr_fixed": ("BUMask", "BUCoeff", "BORepeat", "BFsInside", "BGeRead", "BOFades",
                  "BUIndependent", "BSrMeasure", POWER, SUM),
    "BSrResult": READ + ("BSqResult", "BSrGrid", "BUFree", POWER, "BSrMeasure", "BUChain", "BUIndependent", "BOFades", "Smaller", SUM, ROW),
    "bsr_return": RECORD, "bsr_model": RECORD,
}
NO_TARGET = ("BUBSD", "BUClaim", "BUStep")
NO_RANK = NO_TARGET + ("BUIndependent", "BUAdvance", "BUFree", "BUChain", "BVPick")
NO_RATE = NO_TARGET + ("BGeRead", "BOFades", "BOThin", "BUCoeff", "BORepeat")
INDEPENDENT = {
    **{n: NO_RANK + NO_RATE[3:] for n in
        ("BSrClass", "BSrBlocks", "BSrPoles", "BSrLevel", "BSrWalk", "BSrGrid", "BSrMeasure",
         "bsr_drop", "bsr_size", "bsr_grid")},
    "bsr_count": NO_RATE + ("bsr_grow", "bsr_build", "bsr_nest"),
    "bsr_build": NO_RATE,
    "bsr_read": NO_RATE + ("bsr_build", "bsr_grow"),
    "bsr_measure": NO_RATE + ("bsr_single",),
    "bsr_single": NO_RATE + ("BSrWalk", "BSrMeasure", "BUIndependent", "BUChain"),
    "bsr_flat": NO_TARGET + ("BSrWalk", "BSrMeasure", "BUIndependent", "BUChain"),
    "bsr_period": NO_RANK + NO_RATE[3:],
    **{n: NO_RANK + ("BSrMeasure", "BSrWalk", "BSrGrid") for n in
        ("bsr_rate", "bsr_ratio", "bsr_shift", "bsr_exact", "bsr_joint")},
    "bsr_decide": NO_TARGET + ("bsr_build", "bsr_measure", "BUIndependent"),
    "bsr_three": NO_RANK + NO_RATE[3:],
    "bsr_unit": NO_RANK + ("BSrMeasure", "BSrWalk", "BSrGrid"),
    "bsr_fixed": NO_TARGET + ("bsr_flat",),
    "bsr_match": NO_TARGET + ("bsq_joint",),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed square_return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed square_return files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bsr_return", "bsr_model")}
DIRECT["bsr_return"] = ("polar_select", "bsr_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bsr_result without the bsr_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed square_return kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bsq_result directly. Compare every inherited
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
