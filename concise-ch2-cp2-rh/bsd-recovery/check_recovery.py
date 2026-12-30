"""Audit recovery of a divisor pass from signed reciprocal cancellation.

--build [BRvModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-moments"))
import check_moments as supplier
from check_moments import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-recovery"
SAVED = ROOT / "verification/bsd-recovery"
PREFIX = "BRv"
ENTRY, MODEL, RESULT = (NS + n for n in ("brv_return", "brv_model", "BRvResult"))
LEDGER_KEY = "moments_summary_sha256"
BSD_LEDGER = "95a6d6355d7dc0e2f13e85640e87263fb0c9e48ba6fb0bea51abbee9f5754a6e"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "brv_return": ("polar_select", "brv_result", "bmo_result"),
    "brv_model": ("brv_return", "polar_closed", "polar_recover"),
    "brv_result": ("brv_ordered", "brv_mean", "brv_stable", "brv_layer", "brv_slices",
                   "brv_difference", "brv_proper", "brv_bridge", "bmo_result"),
    "brv_proper": ("brv_negative", "bin_threshold", "bin_fade", "bin_fade_shift", "bsz_totals"),
    "brv_negative": ("brv_cross", "bcn_adjacent"),
    "brv_bridge": ("brv_test", "bmo_reach"),
    "brv_test": ("bu_step", "bu_advance", "bmo_rank", "bsl_active", "bk_unit", "brv_layer", "brv_slice"),
    "brv_difference": ("bmo_read", "brv_gap", "brv_crossing", "bsl_active", "brv_slice"),
    "brv_slices": ("brv_crossing", "bsl_active", "brv_slice", "bsl_seed"),
    "brv_crossing": ("brv_cross", "bcn_adjacent", "bo_initial"),
    "brv_cross": ("brv_reverse", "brv_scale", "bsl_pass", "bsl_total", "bcn_adjacent"),
    "brv_scale": ("bsl_scale", "bsl_total"),
    "brv_ordered": ("brv_reverse", "bo_total_iff"),
    "brv_reverse": ("brv_search", "brv_compare", "bcn_mass_cover", "bq_box_diff"),
    "brv_compare": ("bo_next", "be_mono", "bqh_back"),
    "brv_search": ("bpo_diff", "bqh_back"),
    "brv_gap": ("brv_read",),
    "brv_slice": ("brv_read",),
    "brv_layer": ("brv_read", "bsp_split"),
    "brv_read": ("brv_mean", "brv_uniform", "brv_uniform_thin", "brv_magnify", "brv_adjacent",
                 "brv_stable", "brv_stable_of_uniform", "bo_replace"),
    "brv_uniform_thin": ("brv_first", "brv_tail"),
    "brv_first": ("brv_unscan", "bin_early", "bin_add", "bk_total_prefix"),
    "brv_magnify": ("brv_power",),
    "brv_uniform": ("brv_low", "brv_limit", "bds_box"),
    "brv_limit": ("brv_scan", "brv_unit", "bk_transfer"),
    "brv_scan": ("brv_silent", "bmo_step", "bmo_at"),
    "brv_silent": ("bk_interpolate",),
    "brv_mean": ("brv_mean_zero", "bcn_backward", "bcn_forward"),
    "brv_mean_zero": ("brv_mean_cover", "bcn_mean", "bcn_average_read", "be_drop"),
    "brv_adjacent": ("bcn_adjacent", "brv_stable"),
    "brv_stable": ("brv_front", "brv_cut", "brv_tail", "brv_pair", "brv_bound"),
    "brv_front": ("brv_prefix", "brv_head", "bcn_mass_read"),
    "brv_prefix": ("brv_prefix_total", "brv_prefix_mass", "brv_prefix_zero", "bcn_mean", "bcn_mean_first"),
    "brv_head": ("brv_mean_cover", "bsp_abel", "bsp_cost", "bsp_early"),
    "brv_bound": ("bb_middle_half", "be_plus", "bq_box_diff"),
    "brv_cut": ("brv_cut_diff",),
    "brv_tail": ("brv_cut", "brv_complement"),
    "brv_pair": ("brv_complement", "bo_total_iff", "bmo_loss_totals"),
}
STATEMENTS = {
    "brv_return": ("BRvResult",), "brv_model": ("BRvResult",),
    "BRvResult": ("BMoResult", "BUBSD", "BRvTest", "BUMask", "BUCoeff", "BORepeat",
                  "BSlSlice", "BODiv", "BMoGap", "BOThin", "BOFades", "BOTotal", "BOAgree",
                  "BCnAverage", "BCnZero", "BRvStable", "BRvSaving", "BRvUniform",
                  "BRvRead", "BRvCross", "BInStack", "Smaller", "BSzKeep", "BSzRest", COUNT, POWER, MUL, SUM),
    "BRvTest": ("BOThin", "BUCoeff", "BORepeat", "BUChain", "BULive", "BMoMeet",
                "BUSpan", "BSlSlice", "BODiv", "BCnAverage", "BRvStable"),
    "brv_bridge": ("BUBSD", "BUMask", "BRvTest", "CountPrime", POWER, MUL, SUM),
    "BRvRead": ("BRvSaving", "BRvUniform", "BCnAverage", "BCnZero", "BRvStable",
                "BODiv", "BOFades", "BOThin", SUM),
    "BRvCross": ("Whole", "BOTotal", "Smaller", COUNT, MUL),
    "brv_difference": ("BRvCross", "BRvRead", "BMoGap", "BSlSlice", "BUCoeff", "BOFades"),
    "brv_slices": ("BRvCross", "BRvRead", "BSlSlice", "BUCoeff", "BOFades"),
    "brv_ordered": ("BOTotal", "Within", "BCnZero", "BOAgree"),
    "brv_reverse": ("BOTotal", "BCnZero", "Smaller"),
    "brv_compare": ("BOTotal", "BCnPart", "BOScan", "BCnCovers", "Within", MUL, SUM),
    "brv_mean": ("BCnAverage", "BOThin", "BCnZero"),
    "brv_adjacent": ("BOThin", "BODiv", "BCnZero", "BRvStable"),
    "brv_stable": ("BCnZero", "BOThin", "BODiv", "BRvStable"),
    "BRvStable": ("BRvBound", "BRvTail", "BODiv", "BOData", "Within", COUNT),
    "BRvBound": ("BOTotal", "Within", "Box", MUL, COUNT),
    "BRvCut": ("BOTotal", "Within", "Smaller", COUNT),
    "BRvTail": ("BOTotal", "Within", "Smaller", COUNT),
    "BRvUniform": ("BRvTail", "BOTotal", "BODiv", "BOData", "Within", "Box", MUL, COUNT),
    "BRvPower": ("BOTotal", "Within", "Box", MUL, COUNT, SUM, POWER),
    "BRvSaving": ("BOTotal", "Within", "Box", MUL, COUNT, SUM, POWER),
    "brv_uniform": ("BOData", "BRvPower", "BRvUniform"),
    "brv_uniform_thin": ("BRvUniform", "BOThin"),
    "brv_proper": ("BInStack", "BSzRest", "BSzKeep", "BOFades", "BOTotal", "Smaller", "Within", POWER),
    "brv_negative": ("BOThin", "BODiv", "BInFirst", "BOTotal", "Smaller"),
    "brv_first": ("BRvTail", "BOTotal", "BODiv", "Smaller", SUM),
    "brv_prefix": ("BRvCut", "BCnCovers", "BCnPart", "BSpSlice", "BOScan", SUM),
    "brv_pair": ("BRvCut", "BRvTail", "BODiv", "BOTotal", SUM),
}
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + TEST + ("BUFree", "BMoMeet", "BMoGap") for n in
       ("BRvCross", "BRvBound", "BRvStable", "BRvCut", "BRvTail", "BRvUniform", "BRvPower",
        "BRvSaving", "brv_compare", "brv_search", "brv_reverse", "brv_ordered", "brv_first",
        "brv_prefix", "brv_pair", "brv_scan", "brv_limit", "brv_uniform")},
    **{n: CURVE + ("BUFree", "BMoMeet", "BMoGap") for n in
       ("brv_mean", "brv_stable", "brv_adjacent", "brv_uniform_thin", "brv_read",
        "BRvRead", "brv_layer", "brv_slice", "brv_cross", "brv_crossing", "brv_proper", "brv_negative")},
    **{n: RANK + ("BUFree", "BMoMeet") for n in ("brv_slices", "brv_difference", "brv_gap")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed moments reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed moments files")
    return sources


DIRECT = {
    "brv_return": ("polar_select", "brv_result"),
    "brv_result": ("bmo_result", "brv_bridge", "brv_ordered", "brv_uniform", "brv_slices", "brv_difference", "brv_proper"),
    "brv_test": ("bmo_rank", "bu_step", "bu_advance", "brv_layer", "brv_slice"),
    "brv_read": ("brv_adjacent", "brv_stable", "brv_mean", "brv_uniform_thin", "brv_uniform"),
    "brv_stable": ("brv_front", "brv_pair", "brv_tail", "brv_cut", "brv_bound"),
    "brv_cross": ("brv_reverse", "bcn_adjacent", "bsl_pass", "bsl_total"),
    "brv_reverse": ("brv_search", "brv_compare"),
    "brv_difference": ("bmo_read", "brv_gap", "brv_crossing"),
}


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse brv_result without the brv_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed moments kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bmo_result directly. Compare every inherited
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
    supplier.supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
