"""Audit the effect of moving prime exclusions.

--build [BXdModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-depth-excess"))
import check_depth_excess as supplier
from check_depth_excess import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-spacing-density"
PREFIX = "BXd"
ENTRY, MODEL, RESULT = (NS + n for n in ("bxd_return", "bxd_model", "BXdResult"))
LEDGER_KEY = "depth_excess_summary_sha256"
BSD_LEDGER = "a082aa52790d9c95136dd04a4e3c0b1bf62a4ddb6d0aaec911d1891624db428c"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bxd_column": ("bds_pack_hit", "count_gcd"),
    "bxd_pack": ("bxd_column", "bxd_columns", "bxd_rows", "bk_swap"),
    "bxd_price": ("bxd_pack", "bxd_row"),
    "bxd_row": ("bds_period", "bds_stride"),
    "bxd_split": ("bmc_split", "bxd_dvd_data"),
    "bxd_compare": ("bsz_scan_le", "bds_period"),
    "bxd_bound": ("bds_mono", "bds_period", "bsz_scan_le"),
    "bxd_count": ("bxd_split", "bxd_compare", "bxd_bound", "bmc_period", "bop_grid"),
    "bxd_difference": ("bxd_unit", "biv_remove", "bsp_diff_total", "count_prime_induction"),
    "bxd_strict": ("be_order", "bk_interpolate", "be_mix"),
    "bxd_mix": ("bk_next", "bp_grid", "bxd_data", "bxd_div_data"),
    "bxd_pay": ("bxd_strict", "bhc_assoc"),
    "bxd_raw": ("bxd_peel", "bxd_mix", "bxd_cost", "bxd_pay", "bxd_difference"),
    "bxd_upper": ("bxd_price", "bop_grid", "be_mono"),
    "bxd_cut": ("bpg_cancel", "be_mono"),
    "bxd_change": ("bxd_raw", "bxd_upper", "bxd_cut", "be_reduce"),
    "bxd_late": ("bxd_change", "bxd_count", "bcr_finite"),
    "bxd_all": ("bxd_late", "bxd_le", "be_diff", "be_reduce"),
    "bxd_room": ("bp_grid", "be_mono"),
    "bxd_step": ("bxd_room", "be_add", "be_reduce"),
    "bxd_start": ("bxd_change", "bxd_step", "bxd_space", "row_count_descent", "be_prefix"),
    "bxd_reverse": ("bxd_start", "bxd_step", "bxd_late", "bxd_space", "be_reduce"),
    "bxd_three": ("bop_density", "count_prime_three"),
    "bxd_some": ("bxd_three", "be_reduce"),
    "bxd_fixed": ("bxd_all", "bxd_reverse"),
    "bxd_layer": ("bfs_thin", "bo_more", "bxd_all", "bxd_some", "bxd_reverse"),
    "bxd_same": ("be_scan_outer", "bk_stride"),
    "bxd_origin": ("bxd_same", "bds_diff", "bds_cut", "bsp_cut_div", "bu_omit", "bo_div_iff"),
    "bxd_move": ("bsm_move", "bsm_commute", "bo_div_iff", "bo_layers"),
    "bxd_identify": ("bxd_origin", "bxd_move", "bo_sum_iff", "bo_forward"),
    "bxd_result": ("bmc_result", "bxd_layer", "bxd_fixed", "bxd_identify", "bo_thin",
                   "bge_supply", "bsr_three",
                   "bsr_unit", "bxd_three", "bsr_match", "bsr_decide"),
    "bxd_return": ("polar_select", "bxd_result"),
    "bxd_model": ("bxd_return", "polar_closed"),
}
RECORD = ("BXdResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
SCAN = ("BOScan", "BSpRough", "BAOnes")
PASS = SCAN + ("BDsPass", "BOTotal", "BEBox", "Within", ROW)
STATEMENTS = {
    "BXdSlot": ("BKStride", "BSpRough", "BAOnes", "CountDvd"),
    "BXdPrice": ("CountDvd", MUL, ROW),
    "BXdDiv": ("BFsKeep", "CountDvd", "BAOnes"),
    "BXdMix": ("BXdPrice", "BXdDiv", MUL, SUM),
    "bxd_count": SCAN + ("BFsKeep", "CountDvd", "Within", MUL),
    "bxd_price": SCAN + ("BXdPrice", MUL, "Within"),
    "bxd_change": PASS + ("BODiv", "BXdDiv", "Smaller", MUL, SUM),
    "BXdDense": ("Within", SUM, COUNT),
    "BXdAll": PASS + (MUL,),
    "BXdHit": PASS + ("BXdDense",),
    "BXdSome": ("BXdHit", "Within", COUNT, ROW),
    "bxd_layer": ("BORepeat", "BOFades", "BXdSome", "BXdAll", SUM),
    "bxd_fixed": SCAN + ("BODiv", "BDsPass", "BXdDense", "BOThin"),
    "bxd_identify": ("BOAgree", "BDsPass", "BSpRough", "BSpCut", "BUCoeff", "BODiv",
                     "BORepeat", "CountDvd", "BOTotal", ROW),
    "BXdResult": SCAN + ("BSpCut", "BOAgree", "BOTotal", "BMcResult", "BXdAll", "BXdSome", "BXdDense", "BUCoeff",
                        "BUMask", "BORepeat", "BOFades", "BOThin", "BDsPass", "BUChain",
                        "BUIndependent", "BSrMeasure", "BGeRead", "BGePair", "BFsInside"),
    "bxd_return": RECORD,
    "bxd_model": RECORD,
}
RANK = ("BUIndependent", "BUChain", "BUAdvance", "BUFree", "BUBSD")
INDEPENDENT = {
    **{n: RANK + ("BOFades", "BOThin", "BGeRead", "BUCoeff")
       for n in ("BXdPrice", "BXdDiv", "BXdMix", "BXdDense", "BXdAll", "BXdHit", "BXdSome")},
    "bxd_identify": RANK + ("BGeRead", "BOFades", "BOThin", "BXdAll", "BXdSome"),
    "bxd_layer": RANK + ("BGeRead", "BUCoeff"),
    "bxd_reverse": RANK + ("BGeRead", "BUCoeff", "BXdAll", "BOFades"),
    "bxd_all": RANK + ("BGeRead", "BUCoeff", "BXdSome", "BOFades"),
    "bxd_change": RANK + ("BGeRead", "BUCoeff", "BOFades", "BXdSome", "BXdAll"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed depth_excess reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed depth_excess files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bxd_return", "bxd_model")}
DIRECT["bxd_return"] = ("polar_select", "bxd_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bxd_result without the bxd_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed depth_excess kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bmc_result directly. Compare every inherited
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
