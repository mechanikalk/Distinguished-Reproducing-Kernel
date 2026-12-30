"""Audit blank columns, negative weights and simultaneous prime tests.

--build [BYaModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gc
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-scale"))
import check_scale as supplier
from check_scale import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-mirror"
PREFIX = "BYa"
ENTRY, MODEL, RESULT = (NS + n for n in ("bya_return", "bya_model", "BYaResult"))
CORE_ENTRY = NS + "bya_direct"
LEDGER_KEY = "scale_summary_sha256"
BSD_LEDGER = "cac481452f0b85adb59b72f4949994a318c8fcf22efff83a2d7586862824b292"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "bya_select": ("bxy_blank", "count_prime_induction"),
    "bya_shift": ("bya_shift_cover", "residue_gap_dvd"),
    "bya_cover": ("bya_select", "bcl_axis_factor"),
    "bya_density_step": ("bws_pack",),
    "bya_density": ("bya_density_step", "bop_density", "count_prime_induction"),
    "bya_upper": ("bya_upper_head", "bws_pack"),
    "bya_big_cover": ("bya_density", "bge_scan"),
    "bya_big": ("bya_big_cover", "bds_harmonic"),
    "bya_period": ("bya_big", "bya_density", "bya_cover", "bya_shift", "bya_upper",
                   "bya_compare", "bop_density"),
    "bya_axes": ("bya_period", "bcl_blank", "bcl_axis", "bcl_axis_trace", "bcl_zero",
                 "count_prime_root_iff"),
    "bya_hit": ("bya_axes", "bxy_zero"),
    "bya_block": ("bya_hit", "bnp_interval"),
    "bya_mass": ("bya_block", "bsp_tail_unbounded", "bwy_transfer_mass"),
    "bya_run": ("bya_mass", "bwy_run"),
    "bya_joint": ("bya_mass", "bws_together", "bnp_support", "bul_band", "bxq_link"),
    "bya_core": ("bya_mass", "bya_run", "bya_joint", "bu_begin"),
    "bya_example": ("bya_run",),
    "bya_direct": ("bya_core", "polar_select"),
    "bya_return": ("bya_direct", "bya_example", "bxz_core", "bxz_example", "bxy_core",
                   "bxy_joint", "bxq_core", "bxq_together", "bxw_core", "bvu_core",
                   "bvu_joint", "bdv_core", "bdv_drop", "bkr_bounds", "bkr_across",
                   "bkr_identity", "bkr_only", "bkr_result", "bcd_result", "bcd_drift",
                   "bwy_result", "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result"),
}
ROUTES = {
    **DIRECT,
    "bya_direct": ("polar_select", "bya_shift", "bya_upper", "bya_density", "bya_period", "bya_axes",
                   "bxy_zero_entry", "bya_run", "bya_joint", "bws_together", "bul_band"),
    "bya_return": (*DIRECT["bya_return"], "bxz_delay", "bpo_eight"),
    "bya_model": ("bya_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "bya_density": ("BOData", "BOScan", "BSpRough", "BAOnes", "Within", MUL),
    "bya_upper": ("BOData", "BOScan", "BSpRough", "BSpAvoid", "Within", MUL, SUM),
    "bya_compare": ("Within", MUL, SUM, COUNT, ROW),
    "bya_shift": ("BSpAvoid", "Smaller", "CongruentCount", SUM),
    "bya_cover": ("BOData", "CountPrime", "BSpAvoid", "CongruentCount"),
    "bya_period": ("BOScan", "BSpRough", "BAOnes", "CountPrime", "BSpAvoid", "Within"),
    "bya_axes": ("BUMask", "BSpAvoid", "BUCoeff", "BOScan", "BSpRough", "Within", ROW),
    "bya_hit": ("BWsHit", "BUCoeff", "BSpRough", "BUMask", ROW),
    "bya_block": ("BAInterval", "BUCoeff", "BNpOnly", "BSpRough", "BUMask", ROW),
    "bya_mass": ("BAUnbounded", "BUCoeff", "BNpOnly", "BORepeat", "BSpRough", "BUMask", ROW),
    "bya_run": ("BWsRun", "BUIndependent", "BUMask", ROW),
    "BYaJoint": ("BVOutside", "BAUnbounded", "BWsTogether", "BNpOnly", "BUCoeff",
                 "BXqGrid", "BXqLink", "BSpSame", "BUlBand", "Smaller"),
    "BYaCore": ("BUMask", "BUCoeff", "BORepeat", "BAUnbounded", "BYaJoint", "BWsRun",
                "BUIndependent", ROW),
    "BYaExample": ("BXzAgreement", "BXzScale", "BWsRun", "BUIndependent", "BUCoeff",
                   "BOTotal", "BODiv", "Box", MUL, SUM),
    "bya_direct": ("BYaCore",),
    "BYaResult": ("BXzResult", "BYaCore", "BYaExample"),
    "bya_return": ("BYaResult",),
    "bya_model": ("BYaResult",),
}
NO_BOUND = ("BUBSD", "BUClaim", "BOFades", "BOThin", "BEAfter", "bxy_mass", "bxy_choice")
NO_RANK = NO_BOUND + ("BUIndependent", "BUChain", "BUFree", "BWsRun")
INDEPENDENT = {
    "bya_period": NO_RANK + ("BUMask", "BUCoeff", "BWsHit"),
    "bya_axes": NO_RANK + ("BWsHit",),
    "bya_hit": NO_RANK,
    "bya_mass": NO_RANK,
    "bya_run": NO_BOUND,
    "bya_joint": NO_BOUND,
    "bya_direct": NO_BOUND + ("bxz_example", "bya_example"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed scale reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed scale files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bya_core without the bya_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed scale kernel")
    rows, proofs, *_ = json.loads(raw)
    # Retain the predecessor's proof content and replace its three wrappers.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL, supplier.CORE_ENTRY}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    # Each pinned JSON tree is acyclic and remains live until the nested
    # comparisons return. Avoid repeatedly tracing all previous trees.
    enabled = gc.isenabled()
    try:
        gc.disable()
        supplier.check_predecessors(pinned, statements)
    finally:
        if enabled:
            gc.enable()


if __name__ == "__main__":
    points.main(BRANCH)
