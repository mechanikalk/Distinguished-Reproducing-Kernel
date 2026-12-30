"""Audit finite prime contributions to the original double totals.

--build [BGeModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-harmonic-sign"))
import check_harmonic_sign as supplier
from check_harmonic_sign import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-grid-rate"
PREFIX = "BGe"
ENTRY, MODEL, RESULT = (NS + n for n in ("bge_return", "bge_model", "BGeResult"))
LEDGER_KEY = "harmonic_sign_summary_sha256"
BSD_LEDGER = "401dbbcdfdde2bde00a545f5045b7addc87a885767029d5c608c9a0089c4438e"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bge_period": ("bge_bounded", "bjt_supply", "bk_interpolate", "ba_triangle_scan"),
    "bge_column": ("bge_period", "bge_column_value", "be_forward_stride", "bin_thin"),
    "bge_filter": ("bge_lift_value", "bge_lift_point", "be_scan_add"),
    "bge_cancel": ("bge_mul", "brv_scale", "bin_thin"),
    "bge_restore": ("be_invert", "bge_cancel", "bge_column", "bge_filter"),
    "bge_pass": ("bge_diff", "bge_ones", "bge_cancel", "bsl_reverse"),
    "bge_unit": ("bge_unit_value", "bfs_unit"),
    "bge_rigid": ("bge_constant", "bin_thin", "bge_sub"),
    "bge_rest": ("bge_residual", "bin_thin", "bsl_scale"),
    "bge_measure": ("bsl_total", "bfs_totals", "bge_mul"),
    "bge_layer": ("bfs_thin", "bfs_add", "bmo_loss_div", "bge_rest"),
    "bge_flip": ("bfs_thin", "bfs_add", "bmo_loss_div", "bge_rest"),
    "bge_cross": ("bge_pass", "bfs_diff", "bsp_diff_pass"),
    "bge_shift": ("bge_change", "bge_walk", "bsp_cut_div", "bsp_join"),
    "bge_omit": ("bu_omit", "bo_layers", "bge_keep"),
    "bge_prime": ("bu_prime", "bfs_column", "be_walk", "be_pass", "bge_restore"),
    "bge_fresh": ("bge_shift", "bge_omit", "bge_prime", "bfs_step", "bfs_stable"),
    "bge_supply": ("count_prime_induction", "bge_unit", "bge_scan_one", "bge_dup", "bge_advance", "bop_density"),
    "bge_dup": ("bge_agree", "bfs_dup", "bge_scale"),
    "bge_advance": ("bge_fresh", "bge_pair", "bge_power", "bu_count"),
    "bge_sparse": ("bds_density", "count_common_multiple", "bge_scan"),
    "bge_every": ("bge_sparse", "bge_supply"),
    "bge_single": ("bge_unit", "bge_fresh", "bk_unit"),
    "bge_exact": ("bge_single", "bge_rigid", "bu_count"),
    "bge_misses": ("bce_zero", "bce_split", "ba_single"),
    "bge_points": ("bge_exact", "bge_misses", "bu_count"),
    "bge_pick": ("bge_points", "bce_list", "bce_restore", "bpo_member"),
    "bge_origin": ("bv_example", "bce_cover", "bce_prime", "bce_restore", "bge_terms", "bge_points"),
    "bge_terms": ("bu_count", "bce_split"),
    "bge_joint": ("bge_pick", "bge_flip", "bge_layer"),
    "bge_rank": ("bge_joint", "bge_terms", "bce_prime", "bce_cover", "bv_pick", "bv_forget"),
    "bge_result": ("bhs_result", "bge_origin", "bge_every", "bge_supply", "bge_measure", "bge_rigid", "bge_layer",
                   "bge_fresh", "bge_exact", "bge_terms", "bge_joint", "bge_rank"),
    "bge_return": ("bge_result", "polar_select"),
    "bge_model": ("bge_return", "polar_closed"),
}
RECORD = ("BGeResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
STATEMENTS = {
    "BGeResidual": (SUM, MUL, COUNT, ROW),
    "BGeRate": ("BGeResidual", "BOThin", "BOData"),
    "BGeRead": ("BGeRate", "BFsKeep", "BODiv"),
    "BGeTerms": ("BARead", SUM, MUL, POWER, COUNT),
    "BGeGain": ("BGeRead", "BUCount", "BFsInside", "CountDvd", POWER, MUL),
    "bge_measure": ("BGeRate", "BOTotal", "BAOnes", "BOThin", MUL, SUM),
    "bge_rigid": ("BGeRate", "BOData", MUL, COUNT, ROW),
    "bge_layer": ("BGeRead", "BOFades", "BORepeat", "BFsTest", SUM),
    "bge_fresh": ("BGeGain", "BORepeat", "BUCoeff", "CountDvd", "BGeRead", "BFsInside"),
    "BGePair": ("BGeRead", "BFsInside", "BODiv", MUL, COUNT, ROW),
    "bge_supply": ("BGePair", "BORepeat", "BUCoeff", "BUMask", "BSpRough", "BOScan", COUNT, ROW),
    "bge_every": ("BGePair", "BORepeat", "BUCoeff", "BUMask", "BSpRough", "BOScan", "Within", MUL),
    "bge_exact": ("BGeRead", "BUCount", "BUCoeff", "BORepeat", "BFsInside", "CountPrime", SUM, POWER, MUL),
    "bge_misses": ("BARead", "BUCount", "BCeMiss", "BCeList", "CountRead", "BUPoint", SUM),
    "bge_points": ("BUPoint", "BCeList", "BARead", "BGeRead", "BORepeat", "BUCoeff", "BFsInside", POWER),
    "bge_origin": ("BVOne", "BCeTrial", "BGeTerms", "BGeRead", "BUCoeff", "BFsInside", "BCeWide", "CountPrime"),
    "bge_pick": ("BVPick", "BCeTrial", "BARead", "BGeRead", "BORepeat", "BUCoeff", "BFsInside", POWER),
    "bge_joint": ("BVPick", "BCeTrial", "BGeTerms", "BGeRead", "BORepeat", "BOFades", "BUCoeff", "BFsInside"),
    "bge_rank": ("BUIndependent", "BCeTrial", "BGeTerms", "BGeRead", "BORepeat", "BUCoeff", "BFsInside", SUM),
    "BGeResult": ("BHsResult", "BGePair", "BGeRead", "BGeTerms", "BGeGain", "BVPick", "BCeTrial", "BUIndependent",
                  "BORepeat", "BOFades", "BOThin", "BOTotal", "BAOnes", "BUCoeff", "BUMask", "BUCount"),
    "bge_return": RECORD,
    "bge_model": RECORD,
}
NO_TARGET = ("BUBSD", "BUClaim", "BUStep")
NO_RANK = NO_TARGET + ("BUIndependent", "BUAdvance", "BUFree", "BCeTrial")
NO_CURVE = NO_RANK + ("BUCoeff", "BUMask", "BUHit", "BUError", "BUPoint")
INDEPENDENT = {
    **{n: NO_CURVE for n in (
        "BGeRate", "BGeRead", "bge_period", "bge_measure", "bge_column", "bge_restore",
        "bge_pass", "bge_shift", "bge_unit", "bge_rigid", "bge_rest", "bge_layer", "bge_flip", "bge_sparse", "bge_dup", "BGePair",
    )},
    **{n: NO_RANK for n in ("bge_prime", "bge_fresh", "bge_supply", "bge_advance", "bge_every", "bge_single", "bge_exact")},
    **{n: NO_RANK + ("BOTotal", "BUCoeff", "BOThin", "BOFades") for n in (
        "BGeTerms", "bge_misses", "bge_terms",
    )},
    "bge_points": NO_RANK,
    "bge_pick": NO_TARGET + ("BUIndependent", "bge_layer", "bge_flip"),
    "bge_joint": NO_TARGET + ("BUIndependent",),
    "bge_rank": NO_TARGET,
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed harmonic_sign reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed harmonic_sign files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bge_return", "bge_model")}
DIRECT["bge_return"] = ("polar_select", "bge_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bge_result without the bge_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed harmonic_sign kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bhs_result directly. Compare every inherited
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
