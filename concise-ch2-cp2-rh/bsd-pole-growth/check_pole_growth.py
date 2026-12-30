"""Audit the effect of aggregate pole count.

--build [BHwModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-finite-span"))
import check_finite_span as supplier
from check_finite_span import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-pole-growth"
PREFIX = "BHw"
ENTRY, MODEL, RESULT = (NS + n for n in ("bhw_return", "bhw_model", "BHwResult"))
LEDGER_KEY = "finite_span_summary_sha256"
BSD_LEDGER = "bf28dff13d5c0c3c5b7f0ccb5d03acb08753f34e19ad3eb811544a9a6da7bd42"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bhw_fits": ("bhw_box", "bhw_wide"),
    "bhw_max": ("bhw_fits", "bhw_radius", "bhw_search"),
    "bhw_data": ("bhw_max", "bce_common", "bce_mono", "bpg_test"),
    "bhw_many": ("bce_many", "bce_wide"),
    "bhw_first": ("bce_live", "bpo_one"),
    "bhw_unit": ("bhw_block_total", "bpg_growth", "bpg_split", "bpg_total_add"),
    "bhw_growth": ("bhw_many", "bhw_unit", "bhw_pass"),
    "bhw_cut": ("bhw_data", "bce_common", "ba_single", "bgd_jump"),
    "bhw_rows": ("bhw_cut", "bhw_data"),
    "bhw_split": ("bhw_rows", "bpg_div_add", "bpg_total_add", "bsz_div_scan"),
    "bhw_detect": ("bhw_first", "bhw_take", "bhw_split"),
    "bhw_gap": ("bhw_growth", "bhw_split", "bpg_growth"),
    "bhw_rank": ("bhw_detect", "bhw_gap", "bhw_rows"),
    "bhw_rigid": ("bpg_agree", "bpg_recover", "bpg_rest", "bhw_rank", "bhw_first", "bhw_cut"),
    "bhw_cross": ("bhw_cut", "bsp_factor"),
    "bhw_product": ("bhw_cross", "bhw_many", "bhw_first", "bpg_witness", "bce_prime"),
    "bhw_factors": ("bhw_product", "bhw_rigid", "bsp_factor"),
    "bhw_high": ("bhw_absorb", "bhw_gap", "bhw_small"),
    "bhw_square": ("bsq_windows", "bpg_growth"),
    "bhw_peaks": ("bhw_above", "bhw_square", "bhw_gap", "bhw_absorb"),
    "bhw_earlier": ("bu_begin", "bu_more", "bu_index"),
    "bhw_result": ("bzk_result", "bhw_data", "bhw_earlier", "bhw_gap", "bhw_high",
                   "bhw_peaks", "bhw_rank", "bhw_rigid", "bhw_rows", "bhw_split", "bfs_thin",
                   "bhw_product", "bhw_factors", "bhw_cross"),
    "bhw_return": ("polar_select", "bhw_result"),
    "bhw_model": ("bhw_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BHwFits": ("BCeWide", "Box"),
    "BHwMax": ("BHwFits", COUNT, "Within"),
    "BHwLoss": ("BPgPrime", "BHwMax", "BHwFits", "BCeTotal", ROW),
    "BHwCut": ("BPgPrime", "BHwMax", "BHwFits", "BARead", "BCeGate", SUM, ROW),
    "BHwGap": ("BHwCut", "BODiv", "BORepeat", "BOTotal", "BPgUnit", "BUCoeff", SUM, MUL, "Smaller"),
    "BHwHigh": ("BODiv", "BOTotal", "BPgUnit", "Smaller", MUL),
    "BHwPeaks": ("BODiv", "BOTotal", "BPgUnit", "Smaller", "Box", MUL, "Within"),
    "bhw_growth": ("BHwLoss", "BUIndependent", "BPgUnit", "BODiv", "BOTotal", "Within"),
    "bhw_split": ("BHwCut", "BHwLoss", "BORepeat", "BUCoeff", "BODiv", "BOTotal", SUM, COUNT),
    "bhw_rank": ("BHwCut", "BHwGap", "BORepeat", "BUCoeff", "BODiv", "BOTotal", "BUIndependent"),
    "bhw_rigid": ("BHwCut", "BOAgree", "BORepeat", "BUCoeff", "BUIndependent", ROW),
    "bhw_cross": ("BHwCut", "BHwLoss", "BUCoeff", MUL, SUM, "CountPrime", "CountDvd"),
    "bhw_product": ("BHwCut", "BUCoeff", "BUIndependent", MUL, "CountPrime", "CountDvd"),
    "bhw_factors": ("BBFactors", "BHwCut", "BUCoeff", "BUIndependent"),
    "bhw_high": ("BUIndependent", "BOThin", "BHwCut", "BHwHigh"),
    "bhw_peaks": ("BUIndependent", "BOFades", "BHwCut", "BHwHigh", "BHwPeaks"),
    "BHwResult": ("BZkResult", "BHwLoss", "BHwGap", "BHwCut", "BHwHigh", "BHwPeaks",
                  "BOAgree", "BUIndependent", "BOFades", "BUCoeff", "BORepeat", "BUMask"),
}
NO_FADE = ("BOThin", "BOFades", "BUBSD")
NO_RANK = ("BUPoint", "BUFree", "BUIndependent", "BUChain", "BUSpan", "BUClosed")
INDEPENDENT = {
    **{n: NO_RANK + NO_FADE for n in ("BHwFits", "BHwMax", "BHwLoss", "BHwCut",
                                      "BHwGap", "BHwHigh", "BHwPeaks")},
    **{n: NO_FADE for n in ("bhw_growth", "bhw_gap", "bhw_rank", "bhw_rigid", "bhw_detect",
                            "bhw_cross", "bhw_product", "bhw_factors")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed finite_span reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed finite_span files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bhw_return", "bhw_model")}
DIRECT["bhw_return"] = ("polar_select", "bhw_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bhw_result without the bhw_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed finite_span kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bzk_result directly. Compare every inherited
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
