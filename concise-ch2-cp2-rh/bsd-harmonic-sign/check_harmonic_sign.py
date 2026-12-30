"""Audit signed harmonic bounds forced by later fading.

--build [BHsModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-cell-return"))
import check_cell_return as supplier
from check_cell_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-harmonic-sign"
PREFIX = "BHs"
ENTRY, MODEL, RESULT = (NS + n for n in ("bhs_return", "bhs_model", "BHsResult"))
LEDGER_KEY = "cell_return_summary_sha256"
BSD_LEDGER = "859cc75ca70089465c0d12e4c46a27865a7d0e690e6ce3bae1d05ee7f97f6440"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bhs_whole": ("row_count_descent", "bp_even_product", "count_prime_factor", "cd_drop"),
    "bhs_square": ("bce_search", "count_square_bound", "bs_neg_sq"),
    "bhs_root": ("bhs_square", "bhs_whole", "by_div"),
    "bhs_live": ("bhs_root", "denominator_cube", "zr_mul", "zr_add"),
    "bhs_chain": ("bu_closed", "bu_more", "bu_seed", "bu_old"),
    "bhs_positions": ("BVFresh", "BVInsert", "bu_old"),
    "bhs_forced_depth": ("bhs_positions", "bhs_span"),
    "bhs_proper": ("bhs_live", "bv_forget", "bu_closed"),
    "bhs_off": ("frame_complete",),
    "bhs_detect": ("bhs_exclude", "bhs_proper", "bv_forget"),
    "bhs_rank": ("bhs_detect", "bv_pick", "bhs_exclude", "bce_trial"),
    "bhs_fit": ("bhs_detect", "bce_cover", "bce_pick", "bce_prime", "bo_begin"),
    "bhs_term": ("bcn_kernel", "bcn_four", "bcn_clear"),
    "bhs_mix": ("bcn_abel", "bcn_collect", "bhs_term"),
    "bhs_mass": ("bhs_mix", "bhs_sum", "bcn_normalize", "bcn_volume"),
    "bhs_mean": ("bcn_mean", "bhs_end", "bcn_enlarge", "be_drop"),
    "bhs_next": ("bds_change", "bk_total_prefix", "ba_fold_column"),
    "bhs_area": ("bhs_mass", "bhs_next", "biv_original"),
    "bhs_average": ("bhs_area", "bhs_mean", "biv_original"),
    "bhs_prefix": ("biv_earlier", "bhs_area", "bhs_average", "biv_original"),
    "bhs_join": ("bo_last", "bhs_move", "bo_more"),
    "bhs_band": ("bhs_join", "bhs_prefix", "bsp_split"),
    "bhs_bracket": ("bgr_scale",),
    "bhs_lower": ("bcl_floor", "bsx_scan", "bsz_flat_mono"),
    "bhs_compare": ("bhs_divide", "bhs_eight", "bhs_lower", "bhs_pay", "bws_harmonic"),
    "bhs_ratio": ("bhs_compare", "bcn_enlarge", "be_drop", "count_common_multiple"),
    "bhs_relative": ("bhs_average", "bhs_bracket", "bhs_ratio", "biv_first"),
    "bhs_read": ("bcn_average_read", "bmag_size_data", "count_common_multiple"),
    "bhs_layer": ("bhs_relative", "bmd_family", "bsl_layer", "bo_replace", "bu_reading"),
    "bhs_result": ("bce_result", "bhs_off", "bhs_proper", "bhs_chain", "bhs_forced_depth",
                   "bhs_fit", "bhs_rank", "bhs_band", "bhs_layer", "bhs_read", "bcn_mass", "biv_supply"),
    "bhs_return": ("polar_select", "bhs_result", "bce_result"),
    "bhs_model": ("bhs_return", "polar_closed", "polar_recover"),
}
RECORD = ("BHsResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
STATEMENTS = {
    "bhs_square": ("Whole", MUL),
    "bhs_whole": ("Whole", "ZRational", MUL),
    "bhs_live": ("Whole", "ZRational", "BULive"),
    "bhs_span": ("BCeTrial", "BUClosed"),
    "bhs_chain": ("BCeTrial", "BUChain", "BUClosed", "BULive"),
    "bhs_forced_depth": ("BCeTrial", ROW),
    "bhs_proper": ("BCeTrial", "BVPick", "BULive", "ZRational", ROW),
    "bhs_detect": ("BCeTrial", "BUChain", "BVPick", "ZRational"),
    "bhs_rank": ("BCeTrial", "BUIndependent", "ZRational"),
    "bhs_fit": ("BCeTrial", "BCeFit", "BCeIn", "BCeWide", "BUCoeff", "BOTotal", "BUMask", "BORepeat"),
    "bhs_mass": ("BCnPart", "BOScan", "BEBox", "BOTotal", "BODiv", "Within", "Box", MUL),
    "bhs_mean": ("BCnPart", "BCnCovers", "BSpSlice", "BOTotal", "BEBox", "Box"),
    "BHsArea": ("BCnPart", "BOScan", "Box", COUNT, MUL),
    "BHsAverage": ("BSpSlice", "BOTotal", "Box", COUNT, MUL),
    "BHsPrefix": ("BHsArea", "BHsAverage", "BOTotal", "BIvHarmonic", "BEBox", "Within", POWER, MUL),
    "BHsBand": ("BHsPrefix", "BORepeat", SUM, COUNT, ROW),
    "bhs_band": ("BHsBand", "BOData", "BOFades", "Within"),
    "BHsRelative": ("BOTotal", "BSmSize", "BSpSlice", "Box", "Within", MUL, COUNT, ROW),
    "bhs_relative": ("BHsRelative", "BOThin", "BODiv", "BMagCover", "BSmSize"),
    "bhs_layer": ("BHsRelative", "BORepeat", "BOFades", "BSpRough", "BUCoeff", "BUMask", SUM),
    "BHsResult": ("BCeResult", "BCeTrial", "BCeFit", "BUChain", "BUIndependent", "BVPick", "ZRational",
                  "BORepeat", "BOFades", "BUCoeff", "BUMask", "BHsRelative", "BHsBand", "BIvHarmonic"),
    "bhs_return": RECORD,
    "bhs_model": RECORD,
}
NO_RANK = ("BUClaim", "BUBSD", "BUIndependent", "BUAdvance", "BUFree", "BCeTrial")
NO_CURVE = NO_RANK + ("BUCoeff", "BUPoint", "BUMask", "BUHit", "BUError")
NO_FADING = ("BOThin", "BOFades", "BUClaim", "BUBSD")
NO_TOTAL = NO_FADING + ("BORepeat", "BUCoeff", "BOTotal", "BUHit")
INDEPENDENT = {
    **{n: NO_TOTAL for n in (
        "bhs_span", "bhs_chain", "bhs_positions", "bhs_forced_depth", "bhs_live",
        "bhs_proper", "bhs_off", "bhs_detect", "bhs_rank",
    )},
    "bhs_fit": NO_FADING + ("BUIndependent",),
    **{n: NO_CURVE + NO_FADING for n in (
        "bhs_whole", "bhs_square", "bhs_root", "bhs_term", "bhs_mix", "bhs_mass", "bhs_mean",
        "bhs_lower", "bhs_compare", "bhs_ratio", "bhs_read",
        "BHsRelative", "BHsArea", "BHsAverage", "BHsPrefix", "BHsBand",
    )},
    **{n: NO_CURVE for n in ("bhs_band", "bhs_prefix", "bhs_relative", "bhs_area", "bhs_average")},
    "bhs_layer": NO_RANK,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed cell_return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed cell_return files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bhs_return", "bhs_model")}
DIRECT["bhs_return"] = ("polar_select", "bhs_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bhs_result without the bhs_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed cell_return kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bce_result directly. Compare every inherited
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
