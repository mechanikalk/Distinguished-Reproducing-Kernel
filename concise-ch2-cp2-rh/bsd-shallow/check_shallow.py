"""Audit the original signed totals and the one- and two-pair deletion tests.

--build [BHqModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-depth-signs"))
import check_depth_signs as supplier
from check_depth_signs import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-shallow"
PREFIX = "BHq"
ENTRY, MODEL, RESULT = (NS + n for n in ("bhq_return", "bhq_model", "BHqResult"))
LEDGER_KEY = "depth_signs_summary_sha256"
BSD_LEDGER = "5eec0f65bdce94527d797dbd7cdd1541627275c1ba0c901aa5828dd90c2a9a6e"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bhq_first": ("bhq_single", "bpo_first", "bpo_one", "bu_mask"),
    "bhq_calibrate": ("bgd_jump", "bu_reading", "bv_balance", "bv_single"),
    "bhq_list": ("bcu_loss", "bhq_calibrate", "bu_count", "bu_mask", "bv_join", "bv_keep", "bv_map"),
    "bhq_model": ("bhq_return", "polar_closed", "polar_recover"),
    "bhq_unique": ("bgd_jump", "bv_single"),
    "bhq_skip": ("bhq_list", "bhq_point", "bsg_cases", "bsg_same_tally", "bv_all", "bv_join",
                 "bv_map"),
    "bhq_offset": ("bhq_point", "bhq_skip", "bhq_test", "bhq_unique", "bo_layer", "bsg_cases",
                   "bu_reading", "bv_map"),
    "bhq_point": ("bds_bound", "bgd_lift", "bu_clear", "bu_error_unique", "bv_cell_move", "bv_keep",
                  "bv_map", "bv_scan", "count_common_multiple"),
    "bhq_move": ("bo_begin", "bo_last", "bo_more"),
    "bhq_depth": ("bgd_jump", "bo_index", "bo_layer", "bu_at", "bu_mask", "bu_reading", "bu_start",
                  "cd_move"),
    "bhq_rank": ("bhq_chain", "bhq_depth", "bhq_move", "bu_index", "bu_mask"),
    "bhq_result": ("bhq_chain", "bhq_depth", "bhq_first", "bhq_offset", "bhq_rank", "bhq_support",
                   "bo_replace", "bu_reading", "bws_result"),
    "bhq_return": ("bhq_result", "polar_select", "bws_result"),
    "bhq_single": ("bcu_empty", "bhq_fit"),
    "bhq_new": ("bcu_empty", "bcu_insert", "bhq_fit", "bhq_point", "bhq_single", "bhq_test",
                "bv_join", "bv_map"),
    "bhq_step": ("bhq_new", "bu_span"),
    "bhq_chain": ("bhq_step", "bu_begin", "bu_closed", "bu_more"),
    "bhq_support": ("bhq_test", "bnp_live", "bnp_only", "bnp_support", "bo_layer", "bsp_rough_data",
                    "bu_reading", "bu_start", "bws_restrict"),
    "bhq_test": ("bcu_insert", "bhq_list", "bhq_point", "bsg_cases", "bsg_same_tally", "bv_join",
                 "bv_map"),
    "bhq_fit": ("bhq_test", "bv_join", "bv_map", "bv_witness"),
}
STATEMENTS = {
    "bhq_first": ("BHqAt", "BORepeat", "BOTotal", "BPoAt", "BUCoeff", "BUIndependent", "BUMask",
                  "BVInsert", "BVOutside", "CountPrime", SUM, ROW, "Whole", "ZRational"),
    "BHqAt": ("BGdJump", "BVTally", SUM),
    "bhq_calibrate": ("BHqAt", "BORepeat", "BOTotal", "BUCoeff", "BUCount", "BUMask", "BVTally",
                      "CountDvd", "CountPrime", SUM, ROW, "Whole"),
    "bhq_list": ("BCuList", "BHqAt", "BORepeat", "BOTotal", "BUCoeff", "BUMask", "BVOutside", SUM,
                 ROW, "Whole"),
    "bhq_model": ("BHqResult",),
    "bhq_unique": ("BHqAt", "BOData", "BOTotal", "CountPrime", ROW),
    "bhq_skip": ("BCuFresh", "BCuList", "BHqAt", "BORepeat", "BOTotal", "BUCoeff", "BUMask",
                 "BUPoint", "BVInsert", "BVOutside", SUM, ROW, "Whole", "ZRational"),
    "bhq_offset": ("BCuFresh", "BCuList", "BHqAt", "BORepeat", "BOTotal", "BUCoeff", "BUMask",
                   "BUPoint", "BVInsert", "BVOutside", SUM, ROW, "Whole", "ZRational"),
    "bhq_point": ("BUPoint", "BVInsert", "BVOutside", "BVTally", "Whole", "ZRational"),
    "bhq_move": ("BORepeat", ROW),
    "bhq_depth": ("BGdJump", "BORepeat", "BOTotal", "BUCoeff", "BUMask", "CountPrime", SUM, ROW,
                  "Whole"),
    "BHqRank": ("BGdJump", "BHqChain", "CountPrime", SUM),
    "bhq_rank": ("BHqRank", "BORepeat", "BOTotal", "BUCoeff", "BUIndependent", "BUMask", ROW,
                 "Whole"),
    "BHqResult": ("BCuFresh", "BCuList", "BGdJump", "BHqAt", "BHqChain", "BHqRank", "BOFades",
                  "BORepeat", "BOThin", "BOTotal", "BPoAt", "BSpSame", "BUChain", "BUCoeff",
                  "BUIndependent", "BUMask", "BUPoint", "BVInsert", "BVOutside", "BWsResult",
                  "CountDvd", "CountPrime", SUM, ROW, "Whole", "ZRational", COUNT),
    "bhq_result": ("BHqResult",),
    "bhq_return": ("BHqResult",),
    "bhq_single": ("BHqAt", "BORepeat", "BOTotal", "BUCoeff", "BUMask", "BUPoint", "BVInsert",
                   "BVOutside", ROW, "Whole", "ZRational"),
    "BHqNew": ("BHqAt", "BVInsert", "BVOutside", SUM, "ZRational"),
    "bhq_new": ("BHqNew", "BORepeat", "BOTotal", "BUCoeff", "BULive", "BUMask", ROW, "Whole"),
    "BHqStep": ("BHqNew", "BUSpan"),
    "bhq_step": ("BHqStep", "BORepeat", "BOTotal", "BUClosed", "BUCoeff", "BUFree", "BULive",
                 "BUMask", ROW, "Whole"),
    "BHqChain": ("BHqStep", "BUSpan", SUM, ROW),
    "bhq_chain": ("BHqChain", "BORepeat", "BOTotal", "BUChain", "BUCoeff", "BUMask", ROW, "Whole"),
    "bhq_support": ("BCuFresh", "BCuList", "BHqAt", "BORepeat", "BOThin", "BOTotal", "BSpSame",
                    "BUCoeff", "BUMask", "BUPoint", "BVInsert", "CountDvd", "CountPrime", SUM, ROW,
                    "Whole", "ZRational", COUNT),
    "bhq_test": ("BCuFresh", "BCuList", "BHqAt", "BORepeat", "BOTotal", "BUCoeff", "BUMask",
                 "BUPoint", "BVInsert", "BVOutside", SUM, ROW, "Whole", "ZRational"),
    "bhq_fit": ("BCuFresh", "BCuList", "BHqAt", "BORepeat", "BOTotal", "BUCoeff", "BUMask",
                "BUPoint", "BVInsert", "BVOutside", SUM, ROW, "Whole", "ZRational"),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUChain", "BUIndependent", "BUAdvance", "BOThin", "BOFades",
                     "BCuList", "BVList", "BVPick", "BSgMeet", "BPySteps", "BORepeat", "BUCoeff")
       for n in ("BHqAt", "BHqNew", "BHqStep", "BHqChain", "BHqRank")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BOThin", "BOFades")
       for n in ("bhq_calibrate", "bhq_list", "bhq_point", "bhq_test", "bhq_fit", "bhq_skip",
                 "bhq_unique", "bhq_offset", "bhq_single", "bhq_new", "bhq_depth")},
    **{n: CLAIMS + ("BOThin", "BOFades", "BSgMeet", "BPySteps")
       for n in ("bhq_step", "bhq_chain", "bhq_rank", "bhq_first")},
    "bhq_support": CLAIMS + ("BUFree", "BUIndependent", "BUAdvance"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed depth signs reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed depth signs files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bhq_return", "bhq_model")}
DIRECT["bhq_return"] = ("polar_select", "bhq_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bhq_result without the bhq_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed depth signs kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bws_result directly. Compare every inherited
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
