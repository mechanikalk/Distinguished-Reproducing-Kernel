"""Audit changes of coordinates and the original signed totals.

--build [BXzModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-column-weight"))
import check_column_weight as supplier
from check_column_weight import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-scale"
PREFIX = "BXz"
ENTRY, MODEL, RESULT = (NS + n for n in ("bxz_return", "bxz_model", "BXzResult"))
CORE_ENTRY = NS + "bxz_direct"
LEDGER_KEY = "column_weight_summary_sha256"
BSD_LEDGER = "57c4f68a73a64c31087e9d1f2f9ed6ae060312380cc8cb6747cd86974fb4d615"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "bxz_error": ("bxz_cube",),
    "bxz_point": ("bxz_error",),
    "bxz_line": ("bxz_inverse", "bxz_send"),
    "bxz_grid_hit": ("bxz_error", "bor_hit", "bgd_hit"),
    "bxz_grid": ("bcv_inject", "bxz_grid_hit", "bxz_grid_cancel", "bxz_grid_pre"),
    "bxz_chain": ("bxz_chain_map", "bxz_inverse"),
    "bxz_chain_map": ("bxz_chain_free", "bxz_chain_span", "bu_more"),
    "bxz_chain_free": ("bxz_chain_span",),
    "bxz_fixed": ("bxz_horizontal", "bxz_linear"),
    "bxz_forced": ("bxz_vertical", "bxz_fixed", "bxz_error"),
    "bxz_support": ("bxz_mask", "bu_mask", "count_euclid"),
    "bxz_compare": ("bxz_chain", "bxz_grid", "be_finite", "be_finite_compare", "be_finite_fades",
                    "bo_layers", "biv_exact", "bxz_support"),
    "bxz_prefix_div": ("bu_omit", "count_prime_factor"),
    "bxz_prefix": ("bxz_prefix_div", "ba_triangle_double"),
    "bxz_late": ("bxz_scan", "bxz_lower", "ba_triangle_double", "bk_upper"),
    "bxz_delay": ("count_common_multiple", "bxz_compare", "bxz_make", "bxz_prefix", "bxz_late"),
    "bxz_example": ("bpo_result", "bxz_delay"),
    "bxz_restrict": ("bxz_make", "bxz_compare", "count_common_multiple"),
    "bxz_core": ("bxz_forced", "bxz_single", "bxz_delay", "bxz_restrict", "bxz_compare"),
    "bxz_direct": ("polar_select", "bxz_core"),
    "bxz_return": ("bxz_direct", "bxz_example", "bxy_core", "bxy_joint", "bxq_core", "bxq_together", "bxw_core", "bvu_core", "bvu_joint", "bdv_core", "bdv_drop",
                   "bkr_bounds", "bkr_across", "bkr_identity", "bkr_only", "bkr_result", "bcd_result",
                   "bcd_drift", "bwy_result", "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result"),
}
ROUTES = {
    **DIRECT,
    "bxz_error": ("bxz_cube", NS.removesuffix("RH.") + "hs_cube_product"),
    "bxz_direct": ("polar_select", "bxz_forced", "bxz_error", "bxz_line", "bxz_chain_map",
                   "bxz_grid_hit", "bxz_compare", "bxz_restrict", "bxz_prefix", "bxz_late"),
    "bxz_return": (*DIRECT["bxz_return"], "bxz_delay", "bpo_eight"),
    "bxz_model": ("bxz_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BXzScale": ("ZRational", ROW, MUL),
    "BXzTest": ("BUError", MUL),
    "bxz_forced": ("BXzScale", "BXzTest", "ZRational", SUM, ROW),
    "bxz_single": ("BXzScale", ROW),
    "bxz_error": ("BXzScale", "BUError", MUL),
    "bxz_grid_hit": ("BXzScale", "BUHit", "BQCell", "BVCell"),
    "bxz_grid": ("BXzScale", "BUCount", "CountDvd", "CountPrime", ROW),
    "bxz_line": ("BXzScale", "BULine", MUL),
    "bxz_chain_free": ("BXzScale", "BUFree", MUL),
    "bxz_chain_map": ("BUChain", "BXzScale", MUL),
    "bxz_chain": ("BXzScale", "BUIndependent"),
    "bxz_support": ("BXzScale", "BUMask", "CountDvd", "CountPrime", ROW, MUL),
    "BXzAgreement": ("BUClaim", "BUIndependent", "BOFades", "BUCount", "CountDvd", "BUCoeff",
                     "BOAgree", "BORepeat", "BOTotal", MUL),
    "bxz_compare": ("BXzAgreement", "BXzScale", "BUMask"),
    "bxz_prefix": ("BACovers", "BUMask", "BOTotal", "BUCoeff", "BODiv", "Box", MUL, SUM),
    "bxz_late": ("BORepeat", "BOTotal", "BUCoeff", "Smaller", "Box", "BACovers", MUL),
    "BXzPrefix": ("BUCoeff", "Within", "BOTotal", "BODiv", "BORepeat", "Smaller", "Box", MUL, SUM),
    "bxz_delay": ("BXzPrefix", "BXzAgreement", "BXzScale", "BUMask", COUNT, ROW, SUM),
    "bxz_restrict": ("BUBSD", "BUClaim", "BUMask", "BACovers", COUNT),
    "BXzExample": ("BXzAgreement", "BXzScale", "BUIndependent", "BUCoeff", "BOTotal", "Box", MUL, SUM),
    "BXzCore": ("BXzPrefix", "BXzAgreement", "BXzScale", "BXzTest", "BUBSD", "BUClaim", "BACovers"),
    "bxz_direct": ("BXzCore",),
    "BXzResult": ("BXyResult", "BXzCore", "BXzExample"),
    "bxz_return": ("BXzResult",),
    "bxz_model": ("BXzResult",),
}
NO_CLAIM = ("BUBSD", "BUClaim", "BOFades", "BOThin")
NO_RANK = NO_CLAIM + ("BUIndependent", "BUChain", "BUFree")
INDEPENDENT = {
    "bxz_forced": NO_RANK + ("BUMask", "BUCount", "BUCoeff", "BOTotal", "BULine"),
    "bxz_chain": NO_CLAIM + ("BUCount", "BUCoeff", "BOTotal", "BUMask"),
    "bxz_grid": NO_RANK + ("BUCoeff", "BOTotal", "BULine"),
    "bxz_support": NO_RANK + ("BUCount", "BUCoeff", "BOTotal"),
    "bxz_late": NO_RANK + ("BXzScale",),
    "bxz_prefix": NO_RANK + ("BXzScale",),
    "bxz_compare": ("BUBSD", "bxz_delay", "bxz_restrict"),
    "bxz_delay": ("BUBSD", "bxz_restrict"),
    "bxz_restrict": ("bxz_delay", "bxz_example"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed column_weight reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed column_weight files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bxz_core without the bxz_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed column_weight kernel")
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
