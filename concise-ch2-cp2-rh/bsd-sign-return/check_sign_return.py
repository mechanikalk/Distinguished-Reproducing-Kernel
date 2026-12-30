"""Audit prime sign persistence through divisor passes.

--build [BLjModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-line-recovery"))
import check_line_recovery as supplier
from check_line_recovery import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-sign-return"
PREFIX = "BLj"
ENTRY, MODEL, RESULT = (NS + n for n in ("blj_return", "blj_model", "BLjResult"))
CORE_ENTRY = NS + "blj_direct"
LEDGER_KEY = "line_recovery_summary_sha256"
BSD_LEDGER = "3bdf9b34ac0070c988496866d85ce518c8c95651e2df59c2ad6fdcd4cc31b227"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "blj_first": ("bul_sign", "bqh_back"),
    "blj_strip_step": ("bv_power", "be_skip", "be_mono"),
    "blj_strip": ("blj_strip_step", "bo_layer", "bk_unit", "bo_more", "bo_begin"),
    "blj_small_step": ("bpy_small", "bpy_full", "bpy_column"),
    "blj_small": ("blj_small_step", "bds_harmonic_add"),
    "blj_large": ("bpy_large_next", "bpy_full", "bpy_column", "bo_prime"),
    "blj_reduce": ("be_mono",),
    "blj_tail": ("blj_reduce", "blj_small", "blj_large", "blj_strip", "bu_mask", "bv_join"),
    "blj_forward": ("bv_power", "bo_repeat_data"),
    "blj_later": ("blj_forward", "bo_layers", "bsp_join"),
    "blj_extend": ("bqh_back",),
    "blj_jump": ("bin_jump", "blj_conflict"),
    "blj_two": ("bul_sign", "blj_extend", "blj_jump"),
    "blj_pair": ("bsp_earlier", "blj_first", "blj_forward", "blj_two", "blj_later"),
    "blj_same": ("bfr_fraction", "bng_cut", "bcl_exact"),
    "blj_prime": ("blj_tail", "blj_pair", "blj_all"),
    "blj_direct": ("polar_select", "blj_prime"),
    "blj_joint": ("blj_prime", "bmd_negative", "bv_join"),
    "blj_chain": ("blj_joint", "blo_common"),
    "blj_result": ("blj_same", "blj_joint", "blj_chain"),
    "blj_return": ("blj_result", "blj_direct", "bdr_result", "blo_result", "polar_select", "blj_chain"),
    "blj_model": ("blj_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BLjClear": (COUNT,),
    "BLjGrow": (COUNT, SUM, MUL),
    "blj_first": ("BLjClear", "BOData", SUM),
    "blj_strip_step": ("BLjGrow", "BODiv", SUM),
    "blj_strip": ("BLjGrow", "BORepeat"),
    "blj_small_step": ("BUCoeff", "BORepeat", SUM, MUL),
    "blj_small": ("BLjGrow", "BLjClear", "BUCoeff", "BORepeat", SUM),
    "blj_large": ("BLjGrow", "BLjClear", "BUCoeff", "BORepeat"),
    "blj_tail": ("BLjGrow", "BLjClear", "BVOutside", "BORepeat", "BUCoeff", "BUMask", SUM),
    "blj_forward": ("BLjClear", "BORepeat"),
    "blj_later": ("BLjClear", "BORepeat"),
    "blj_jump": ("BInJump",),
    "blj_two": ("BInJump", "BLjClear", SUM),
    "BLjPair": ("BLjClear", "BORepeat", "BInJump", SUM, MUL),
    "blj_pair": ("BLjPair", "BLjClear", "BSpRed", "BORepeat"),
    "blj_same": ("BLjPair", "BSpSame", "BClLoss", "BClOften", "BUCoeff"),
    "blj_prime": ("BLjPair", "BSpRed", "BSpSame", "BUCoeff", "BVOutside", "BORepeat"),
    "blj_joint": ("BVOutside", "BOFades", "BUCoeff", "BLjPair"),
    "blj_chain": ("BUIndependent", "BOFades", "BLoChain", "BUCoeff", "BLjPair"),
    "BLjPrimes": ("BSpSame", "BSpRed", "BLjPair", "BVOutside", "BORepeat", "BUCoeff"),
    "blj_direct": ("BLjPrimes",),
    "BLjCore": ("BSpSame", "BSpRed", "BLjPair", "BClLoss", "BClOften", "BUIndependent",
                "BOFades", "BLoChain", "BUCoeff", "BUMask", "BVOutside", "BORepeat"),
    "BLjResult": ("BDrResult", "BLjCore"),
    "blj_return": ("BLjResult",),
    "blj_model": ("BLjResult",),
}
NO_RANK = ("BUBSD", "BUClaim", "BUChain", "BUIndependent", "BUFree", "BLoChain")
INDEPENDENT = {
    **{n: NO_RANK + ("BOThin", "BOFades") for n in (
        "BLjGrow", "BLjPair", "blj_strip", "blj_forward", "blj_first", "blj_tail",
        "blj_small", "blj_large", "blj_jump", "blj_pair", "blj_prime", "blj_direct")},
    "blj_same": NO_RANK + ("BOFades",),
    "blj_joint": NO_RANK,
    "blj_result": ("BUBSD", "BUClaim", "BDrResult", "BLoResult", "bdr_direct"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed line_recovery reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed line_recovery files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("blj_return", "blj_model")}
DIRECT["blj_return"] = ("blj_direct", "bdr_result", "blo_result", "blj_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse blj_result without the blj_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed line_recovery kernel")
    rows, proofs, *_ = json.loads(raw)
    # The aggregate calls bdr_result directly. Compare every inherited
    # declaration and proof except the previous two returns and model wrapper,
    # which only occur in the pinned supplier's own kernel.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL, supplier.CORE_ENTRY}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    supplier.check_predecessors(pinned, statements)


if __name__ == "__main__":
    points.main(BRANCH)
