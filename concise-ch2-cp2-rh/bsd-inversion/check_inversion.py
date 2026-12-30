"""Audit finite divisor inversion on the original double totals.

--build [BIvModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-crossing"))
import check_crossing as supplier
from check_crossing import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-inversion"
SAVED = ROOT / "verification/bsd-inversion"
PREFIX = "BIv"
ENTRY, MODEL, RESULT = (NS + n for n in ("biv_return", "biv_model", "BIvResult"))
LEDGER_KEY = "crossing_summary_sha256"
BSD_LEDGER = "59f7c8556dc403245c6bca8d998e7e604ab5236cfaf0a47f0c35775286ec4514"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "biv_return": ("polar_select", "biv_result", "bcr_result"),
    "biv_model": ("biv_return", "polar_closed", "polar_recover"),
    "biv_result": ("bcr_result", "biv_supply", "biv_clear", "biv_inverse", "biv_joint",
                   "biv_earlier", "biv_original"),
    "biv_copy": ("bo_start", "bo_next"),
    "biv_copy_total": ("biv_copy",),
    "biv_fit": ("bv_map", "biv_copy_total"),
    "biv_fresh": ("biv_fit",),
    "biv_meet": ("biv_fresh",),
    "biv_build": ("biv_meet",),
    "biv_realize": ("biv_fit", "biv_build"),
    "biv_project": ("bu_mask", "bb_projection", "cd_move"),
    "biv_prime": ("bo_prime",),
    "biv_exact": ("biv_copy_total", "biv_build", "biv_fit"),
    "biv_joint": ("bu_reading", "bb_projection", "biv_project", "biv_prime", "bo_layers",
                  "biv_exact", "bmo_reach", "bsg_rank", "biv_realize", "bo_replace",
                  "bsp_join", "biv_earlier", "biv_original"),
    "biv_stride": ("bk_stride", "bsp_diff_scan", "bhc_unscale"),
    "biv_agree": ("bo_forward", "bo_sum_iff", "be_scan_outer"),
    "biv_end": ("count_prime_factor", "bds_split", "bk_total_prefix", "bds_flip"),
    "biv_split": ("bo_start", "bo_next", "cd_decide"),
    "biv_seen": ("bo_inside", "bqh_back"),
    "biv_branch": ("cd_trans", "bhc_assoc"),
    "biv_past": ("bk_interpolate", "residue_unique", "bk_empty"),
    "biv_single": ("biv_seen", "biv_past", "bk_at_data"),
    "biv_remove": ("count_prime_induction", "biv_agree", "biv_single", "bsp_rough_dup",
                   "biv_split", "biv_branch", "bds_diff", "bds_cut", "biv_stride", "bq_box_diff"),
    "biv_inverse": ("count_common_multiple", "biv_end", "biv_remove"),
    "biv_price": ("bk_interpolate", "be_mono", "be_mix", "be_read"),
    "biv_scan": ("bo_next", "bp_grid"),
    "biv_budget": ("biv_scan", "biv_price", "biv_remove", "bq_box_mul"),
    "biv_supply": ("count_common_multiple", "ba_triangle_scan", "bds_stride", "biv_seen"),
    "biv_clear": ("biv_scan", "bo_prefix", "bhc_assoc"),
    "biv_prefix": ("bds_harmonic_block", "biv_seen"),
    "biv_late": ("bds_harmonic", "biv_prefix"),
    "biv_original": ("biv_end", "count_common_multiple"),
    "biv_first": ("bcr_finite", "biv_late", "biv_prefix", "biv_budget", "be_reduce"),
    "biv_more": ("biv_budget", "biv_prefix", "bmo_pow"),
    "biv_earlier": ("bsp_split", "bcr_zero", "biv_first", "biv_more", "biv_original"),
}
SCALES = ("BIvHarmonic", "BEBox", "Within", COUNT, MUL, POWER)
CUT = ("BDsPass", "BSpRough", "BAOnes", "BKAt")
STATEMENTS = {
    "biv_return": ("BIvResult",), "biv_model": ("BIvResult",),
    "biv_result": ("BIvResult",),
    "BIvResult": ("BCrResult", "BIvJoint", "BIvHarmonic", "BIvRate", "BIvAll", "BOFades",
                  "BUMask", "BOData", "BOScan", "BOTotal", "BODiv", "BKAt", "Box", COUNT, MUL),
    "BIvJoint": ("BUReading", "BBProjection", "BBEdges", "BBLabel", "BUMask", "BUCoeff",
                 "BOAgree", "BORepeat", "CountPrime", "BOTotal", "BSpSlice", "BSgBuild",
                 "BSgFit", "BSgRealize", "BUIndependent", "BOFades", "BOThin", "BIvAll",
                 "BIvRate", ROW, SUM, POWER, MUL),
    "biv_joint": ("BIvJoint", "BUMask", "Whole"),
    "biv_copy": ("BOScan", ROW, COUNT),
    "biv_copy_total": ("BOAgree", "BOTotal", "BSpSlice"),
    "biv_fit": ("BOAgree", "BSgFit"),
    "biv_fresh": ("BOAgree", "BSgFresh"),
    "biv_meet": ("BOAgree", "BSgMeet"),
    "biv_build": ("BOAgree", "BSgBuild"),
    "biv_realize": ("BOAgree", "BSgRealize"),
    "biv_project": ("BOAgree", "BUMask", "BBEdges", "BBLabel", "BUCoeff"),
    "biv_prime": ("BOAgree", "BORepeat", "CountPrime", ROW),
    "biv_exact": ("BOAgree", "BOTotal", "BSpSlice", "BSgBuild", "BSgFit"),
    "biv_stride": ("BSpDiff", "BKAt", "CountPrime", SUM, MUL),
    "biv_agree": ("BOAgree", "BKAt", ROW),
    "biv_end": CUT + ("BACovers", "BOTotal", ROW),
    "BIvPart": (ROW,),
    "biv_split": ("BOScan", "BIvPart", "CountDvd", SUM),
    "biv_seen": ("BOScan", "Within", ROW, COUNT),
    "BIvPay": ("Within", "CountDvd", "BKAt", "Box", COUNT, MUL),
    "biv_branch": ("BIvPay", "BIvPart", "CountPrime", "CountDvd", MUL),
    "biv_past": ("BKAt", "Smaller", ROW),
    "biv_single": ("BIvPay", "BOScan", "BKAt", "Box", MUL),
    "biv_remove": CUT + ("BIvPay", "BODiv", "BOScan", "Box", MUL),
    "biv_inverse": ("BOScan", "BKAt", "BODiv", "BOTotal", "Box", MUL),
    "biv_price": ("BOTotal", "BEBox", "BKAt", "Within", "Box", SUM, MUL),
    "biv_scan": ("BOScan", SUM, MUL),
    "biv_budget": CUT + ("BOScan", "BOTotal", "BODiv", "BEBox", "Box", SUM, MUL),
    "BIvHarmonic": ("BOData", "Within", "BOScan", COUNT, MUL),
    "biv_supply": ("BIvHarmonic", COUNT),
    "biv_clear": ("BIvHarmonic", ROW, MUL),
    "biv_prefix": ("BIvHarmonic", "Within"),
    "biv_late": ("BIvHarmonic", "Within", MUL),
    "BIvRate": SCALES + ("BOTotal",),
    "BIvAll": SCALES + CUT,
    "biv_original": ("BIvAll", "BIvRate"),
    "biv_first": ("BOThin", "BODiv", "BIvAll"),
    "biv_more": ("BIvRate", "BODiv", "BIvAll", SUM),
    "biv_earlier": ("BOData", "BOFades", "BIvAll", COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + GROWTH + ("BUFree", "BSgRealize", "BSgFit") for n in
       ("BIvPart", "BIvPay", "biv_inverse", "biv_remove", "biv_price", "biv_budget",
        "BIvHarmonic", "biv_clear", "biv_supply", "BIvRate", "BIvAll", "biv_copy_total",
        "biv_prime", "biv_original", "biv_more")},
    **{n: CURVE + ("BUFree", "BSgRealize", "BSgFit") for n in ("biv_first", "biv_earlier")},
    **{n: RANK + GROWTH + ("BUFree", "BIvRate", "BIvAll") for n in
       ("biv_fit", "biv_meet", "biv_build", "biv_realize", "biv_exact")},
    "biv_project": RANK + ("BUFree", "BSgRealize", "BSgFit", "BIvRate", "BIvAll"),
    "biv_joint": CLAIMS,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed crossing reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed crossing files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("biv_return", "biv_model")}
DIRECT["biv_return"] = ("polar_select", "biv_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse biv_result without the biv_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed crossing kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bcr_result directly. Compare every inherited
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
