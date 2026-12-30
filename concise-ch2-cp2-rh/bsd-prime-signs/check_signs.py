"""Audit the signed mass on the original prime powers.

--build [BNpModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-grids"))
import check_grids as supplier
from check_grids import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-prime-signs"
SAVED = ROOT / "verification/bsd-prime-signs"
PREFIX = "BNp"
ENTRY, MODEL, RESULT = (NS + n for n in ("bnp_return", "bnp_model", "BNpResult"))
LEDGER_KEY = "grids_summary_sha256"
BSD_LEDGER = "708f44c98a53fea324a5f3f4e177d057a93c944fffd5273fcadd764749cbff0d"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bnp_return": ("polar_select", "bnp_result", "bgd_result"),
    "bnp_model": ("bnp_return", "polar_closed", "polar_recover"),
    "bnp_result": ("bgd_result", "bu_mask", "bo_layer", "bk_unit", "bsp_factor",
                   "bnp_balance", "bsp_split", "bsp_low", "bsp_layer", "bnp_tail", "bnp_link"),
    "bnp_link": ("bgd_pick", "bsp_marked", "bv_join", "bv_forget", "bnp_support", "bnp_live"),
    "bnp_support": ("bsp_same",),
    "bnp_tail": ("bnp_balance", "bnp_half", "bnp_interval", "bsp_tail_unbounded",
                 "bnp_only", "count_common_multiple"),
    "bnp_interval": ("bnp_block_zero", "bnp_block_scan", "be_order", "be_mono", "packet_commute"),
    "bnp_block_scan": ("bnp_block_zero", "bnp_block_term", "bsp_tail_rename", "bds_harmonic_add"),
    "bnp_balance": ("bnp_scan", "bnp_charge", "bnp_sum_hit", "bnp_box", "bsp_rough_one"),
    "bnp_scan": ("bnp_hit", "bp_grid", "bds_harmonic_add"),
    "bnp_hit": ("bnp_exact", "bnp_pair", "bnp_box_hit", "bnp_box_count"),
    "bnp_box_hit": ("bnp_sum_hit",),
    "bnp_box": ("bnp_box_swap", "bnp_box_row"),
    "bnp_box_swap": ("bk_swap", "bds_pad"),
    "bnp_box_row": ("bk_interpolate", "bsz_flat_mono", "bl_fold_scale"),
    "bnp_exact": ("bnp_power_pick", "bnp_power_tail", "bx_block_info", "bsp_rough_data"),
    "bnp_power_pick": ("row_count_descent", "packet_commute", "count_euclid"),
    "bnp_only": ("bnp_power_cases", "bnp_power_move"),
}
STATEMENTS = {
    "bnp_return": ("BNpResult",), "bnp_result": ("BNpResult",), "bnp_model": ("BNpResult",),
    "BNpResult": ("BGdResult", "BUMask", "BUCoeff", "BORepeat", "BOFades", "BACovers",
                  "BSpRough", "BSpSlice", "BNpPart", "BNpOnly", "BACharge", "BOScan",
                  "BAUnbounded", "BAInterval", "BVPick", "BGdTest", "BGdPins", "BSpColumn",
                  "BSpSame", "BOTotal", "Smaller", "Within", "CountPrime", "CountDvd",
                  COUNT, ROW, SUM, MUL, POWER),
    "BNpPower": ("CountPrime", POWER, ROW),
    "BNpOnly": ("BNpPower", ROW),
    "BNpPart": ("CountDvd", "Smaller", COUNT, ROW, MUL),
    "BNpFlip": (SUM,),
    "bnp_exact": ("BBFactors", "BSpRough", "BNpPower", "Smaller", MUL),
    "bnp_hit": ("BSpSlice", "BNpOnly", "BNpFlip", "BNpPart", "BDsPass", SUM, MUL, "Within"),
    "bnp_balance": ("BBFactors", "BSpRough", "BSpSlice", "BACovers", "BNpPart",
                    "BNpOnly", "BACharge", "BOScan", "Within", SUM, MUL),
    "bnp_tail": ("BSpLow", "BBFactors", "BSpRough", "BNpOnly", "BAUnbounded", "BAInterval", SUM),
    "bnp_live": ("BAUnbounded", "Smaller", "BOData"),
    "bnp_support": ("BORepeat", "BSpSame", "BNpOnly", "BSpRough", "CountPrime", POWER),
    "bnp_link": ("BGdTest", "BGdPins", "BSpColumn", "BSpSame", "BVPick", "BOTotal",
                 "BAUnbounded", "BNpOnly", "BSpRough", "Smaller", "BORepeat", POWER),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + GROWTH + ("BUBSD", "BGdTest", "BGdRank", "BUCoeff", "BSpColumn", "BViRead")
       for n in ("BNpPower", "BNpOnly", "BNpPart", "BNpFlip", "bnp_exact", "bnp_box",
                 "bnp_scan", "bnp_balance", "bnp_half", "bnp_support")},
    **{n: RANK + ("BOFades", "BOThin", "BGdTest", "BGdRank", "BUCoeff", "BSpColumn", "BViRead")
       for n in ("bnp_interval", "bnp_tail", "bnp_live")},
    "bnp_link": CLAIMS + ("BOFades", "BOThin", "BViRead", "BGdRank"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed grids reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed grids files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bnp_return", "bnp_model")}
DIRECT["bnp_return"] = ("polar_select", "bnp_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bnp_result without the bnp_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed grids kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bgd_result directly. Compare every inherited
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
