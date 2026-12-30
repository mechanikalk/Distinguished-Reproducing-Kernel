"""Audit the original signed totals on every fixed finite prime support.

--build [BFsModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prime-signs"))
import check_signs as supplier
from check_signs import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-finite-support"
SAVED = ROOT / "verification/bsd-finite-support"
PREFIX = "BFs"
ENTRY, MODEL, RESULT = (NS + n for n in ("bfs_return", "bfs_model", "BFsResult"))
LEDGER_KEY = "signs_summary_sha256"
BSD_LEDGER = "46b2472bd7e3fc3c3a65efa5c7e9c300c5c206759f068458adf0ed3a4d97bb69"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bfs_return": ("polar_select", "bfs_result", "bnp_result"),
    "bfs_model": ("bfs_return", "polar_closed", "polar_recover"),
    "bfs_result": ("bnp_result", "bu_reading", "bo_layer", "bk_unit", "bfs_thin",
                   "bfs_uniform", "bfs_order", "bfs_split", "bfs_rank", "bfs_fresh",
                   "bfs_sum", "bfs_add", "bfs_totals", "bfs_prime", "bcr_zero"),
    "bfs_order": ("bfs_zero", "bfs_dup", "bfs_cut", "bfs_step", "bfs_stable",
                  "bfs_keep", "be_finite_fades", "count_prime_induction"),
    "bfs_zero": ("bfs_unit", "bsp_low", "bsp_entry", "bsp_rough_unit"),
    "bfs_unit": ("bsz_small", "bsz_first", "bo_forward", "bo_thin"),
    "bfs_cut": ("bfs_start", "bfs_walk", "bfs_equal", "bo_layers", "bsp_cut_div", "bsp_join"),
    "bfs_walk": ("bfs_diff", "bsp_diff_pass", "bsp_diff_fades", "bsl_diff_fades"),
    "bfs_start": ("bfs_column", "bfs_filter", "be_walk", "be_fades", "bfs_equal"),
    "bfs_column": ("be_column", "bu_unique", "bsp_base"),
    "bfs_filter": ("bfs_keep_stride",),
    "bfs_diff": ("bfs_keep_stride",),
    "bfs_inside": ("bfs_inside_mul", "count_prime_induction"),
    "bfs_split": ("bfs_add", "bin_thin"),
    "bfs_sum": ("bmo_loss_div", "bo_more"),
    "bfs_totals": ("bk_sum", "bin_thin"),
    "bfs_grid": ("bgd_jump",),
    "bfs_rank": ("bfs_grid", "bv_pick", "bv_witness", "bv_join", "bgd_all", "bgd_one", "bv_forget"),
    "bfs_prime": ("bgd_jump", "bo_prime", "bfs_inside"),
    "bfs_thin": ("bo_replace",),
    "bfs_prefix": ("bo_prefix",),
    "bfs_uniform": ("bfs_prefix", "count_common_multiple", "bo_box"),
}
STATEMENTS = {
    "bfs_return": ("BFsResult",), "bfs_result": ("BFsResult",), "bfs_model": ("BFsResult",),
    "BFsResult": ("BNpResult", "BUMask", "BUCoeff", "BORepeat", "BOFades", "BACovers",
                  "BFsInside", "BFsKeep", "BUIndependent", "BGdTest", "BGdJump",
                  "BOTotal", "BOThin", "Within", "Box", "CountPrime", "CountDvd",
                  COUNT, ROW, SUM, MUL),
    "BFsKeep": (ROW,), "BFsTest": (COUNT, ROW), "BFsStable": (COUNT, ROW, MUL),
    "BFsInside": ("CountPrime", "CountDvd"),
    "bfs_cut": ("BOFades", "BFsKeep", "BSpCut", "BFsStable", "BUCoeff", "BORepeat"),
    "bfs_order": ("BUCoeff", "BUMask", "BORepeat", "BFsInside", "BFsKeep", "BOFades", ROW),
    "bfs_split": ("BFsKeep", "BFsTest", "BOThin"),
    "bfs_totals": ("BOTotal", "BOThin", SUM),
    "bfs_rank": ("BUIndependent", "BGdTest", "BOTotal", "BUCoeff", "BORepeat",
                 "CountPrime", "CountDvd", ROW),
    "bfs_prime": ("BFsInside", "BFsKeep", "BORepeat", "BGdJump", "BOTotal", SUM, ROW),
    "bfs_prefix": ("BFsInside", "BFsKeep", "BOTotal", "BACovers", ROW),
    "bfs_uniform": ("BOThin", "BACovers", "BFsInside", "BFsKeep", "BOTotal", "Box", MUL),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + GROWTH + ("BUBSD", "BGdTest", "BGdRank", "BUCoeff", "BSpColumn", "BViRead")
       for n in ("BFsKeep", "BFsTest", "BFsStable", "BFsInside", "bfs_inside",
                 "bfs_add", "bfs_sum", "bfs_prime", "bfs_prefix")},
    **{n: RANK + ("BUBSD", "BUClaim", "BGdTest", "BGdRank", "BViRead")
       for n in ("bfs_unit", "bfs_cut", "bfs_order", "bfs_totals", "bfs_split", "bfs_uniform")},
    "bfs_rank": CLAIMS + ("BOThin", "BOFades", "BViRead", "BGdRank"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed signs reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed signs files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bfs_return", "bfs_model")}
DIRECT["bfs_return"] = ("polar_select", "bfs_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bfs_result without the bfs_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed signs kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bnp_result directly. Compare every inherited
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
