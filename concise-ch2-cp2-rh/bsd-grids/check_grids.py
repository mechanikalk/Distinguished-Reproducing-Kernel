"""Audit what the original prime grids determine before counting.

--build [BGdModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-views"))
import check_views as supplier
from check_views import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-grids"
SAVED = ROOT / "verification/bsd-grids"
PREFIX = "BGd"
ENTRY, MODEL, RESULT = (NS + n for n in ("bgd_return", "bgd_model", "BGdResult"))
LEDGER_KEY = "views_summary_sha256"
BSD_LEDGER = "ba6c27b3caf09ab3b670877f426c9419643c8e5670477c1408f2e1a0eafd2291"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bgd_return": ("polar_select", "bgd_result", "bvi_result"),
    "bgd_model": ("bgd_return", "polar_closed", "polar_recover"),
    "bgd_result": ("bvi_result", "bu_mask", "bgd_pins", "bgd_same", "bgd_first",
                   "bgd_rank", "bgd_pick"),
    "bgd_pins": ("bgd_pair", "bgd_room", "bgd_range", "bgd_equal", "bb_hit"),
    "bgd_pair": ("bgd_pair_cell", "bcv_cancel_gap", "bv_null_scale"),
    "bgd_pair_cell": ("bu_cell", "bv_diff"),
    "bgd_room": ("bcv_saving", "bcv_room", "bcv_trace", "bqp_partition", "bgd_room_column"),
    "bgd_equal": ("bgd_blank", "bq_box_diff"),
    "bgd_range": ("count_common_multiple", "bds_bound"),
    "bgd_lift": ("bgd_hit", "bv_null_scale", "bgd_blank"),
    "bgd_hit": ("bu_cell", "bp_even_product", "bcv_null", "bv_mul", "bv_add", "bv_diff"),
    "bgd_point": ("bgd_gap", "bgd_lift", "bb_hit"),
    "bgd_seen": ("bv_seen", "bb_hit", "count_common_multiple"),
    "bgd_path": ("bv_forget", "bgd_seen", "bv_avoid", "bv_join"),
    "bgd_chain": ("bgd_point", "bv_first", "bt_take", "bv_cut", "bv_scan"),
    "bgd_jump": ("bo_exists", "bo_sum_data", "bk_next"),
    "bgd_all": ("bv_fit", "bgd_path", "bvi_view", "rr_sign_square", "bgd_jump"),
    "bgd_one": ("bgd_chain", "bu_reading", "rr_sign_square", "bgd_jump", "bv_balance",
                "bv_single", "bgd_index"),
    "bgd_pick": ("bgd_pins", "bgd_all", "bgd_one", "bv_witness"),
    "bgd_rank": ("bv_pick", "bv_forget", "bgd_pick", "bgd_one"),
    "bgd_first": ("bpo_first", "bgd_seen", "bgd_point", "bpo_one"),
    "bgd_spans": ("bu_index", "bu_more", "bgd_spans_same", "bcu_free", "bcu_sub"),
    "bgd_coeff": ("bu_mask", "bgd_coeff_move"),
    "bgd_coeff_move": ("bu_start", "bu_push", "bv_scan", "bgd_coeff_hit"),
    "bgd_same": ("bgd_coeff", "bgd_spans", "bgd_jump", "biv_prime", "bo_layers",
                 "biv_exact", "bo_replace"),
}
STATEMENTS = {
    "bgd_return": ("BGdResult",), "bgd_result": ("BGdResult",), "bgd_model": ("BGdResult",),
    "BGdResult": ("BViResult", "BUBSD", "BUMask", "BUIndependent", "BUCoeff", "BORepeat",
                  "BOFades", "BOTotal", "BGdRank", "BViRead", "BGdTest", "BVPick", "BVOutside",
                  "BGdCell", "BPoAt", "BGdPins", "BGdSame", "CountDvd", "CountPrime", SUM, MUL),
    "BGdCell": ("ZRational", "BVCell", "BBHit", "BQSeen", "Smaller", COUNT, ROW, SUM, MUL),
    "BGdPath": ("BGdCell", "BVCell", "BVMarked", "BUFree", "BUSpan", "BVInsert"),
    "BGdJump": (COUNT, SUM),
    "BGdTest": ("SameViews", "RRReads", "BGdPath", "CountRead", "BVLeft", "BGdJump", SUM),
    "BGdRank": ("CountPrime", "CountDvd", "BGdTest"),
    "BGdPins": ("BGdRange", "BQCell", "BQSeen", "BBHit", ROW, MUL),
    "BGdRange": ("Box", COUNT, SUM, "Smaller"),
    "BGdSame": ("BGdRange", "BBHit", "BUMask", "BUCoeff", "BORepeat", "BGdJump", ROW,
                "BUChain", "BUIndependent", "BOAgree", "BOTotal", "BOFades"),
    "bgd_lift": ("BVCell", "BUHit", "BUError", "Box", "Smaller", COUNT, ROW, MUL),
    "bgd_point": ("BGdCell", "CountPrime", "BUPoint"),
    "bgd_seen": ("BUPoint", "BVOutside", "BGdCell"),
    "bgd_jump": ("BGdJump", "BOTotal", "BOData", "CountPrime", ROW),
    "bgd_chain": ("BGdPath", "BUCount", "BVPick", "BVTally", SUM),
    "bgd_pick": ("BGdPins", "BGdTest", "BVOutside", "BVPick", "BOTotal", "BORepeat", "BUCoeff"),
    "bgd_first": ("BGdCell", "BPoAt", "BUIndependent", "CountDvd", "CountPrime", "BUMask"),
    "bgd_rank": ("BGdRank", "BUIndependent", "BOTotal", "BUCoeff", "BORepeat"),
    "bgd_same": ("BUMask", "CountPrime", "BGdPins", "BGdSame"),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + GROWTH + ("BGdRank", "BGdTest", "BORepeat", "BOTotal", "BViRead")
       for n in ("BGdCell", "BGdPath", "BGdPins", "BGdRange", "bgd_lift", "bgd_point",
                 "bgd_seen", "bgd_equal", "bgd_pair")},
    **{n: CURVE + GROWTH + ("BGdRank", "BGdTest", "BORepeat", "BViRead")
       for n in ("BGdJump", "bgd_jump")},
    **{n: CURVE + GROWTH + ("BORepeat", "BOTotal", "BViRead")
       for n in ("BGdRank", "BGdTest")},
    **{n: GROWTH + ("BViRead", "BGdSame") for n in
       ("bgd_all", "bgd_one", "bgd_pick", "bgd_rank", "bgd_first")},
    "bgd_pins": RANK + GROWTH + ("BViRead", "BGdRank", "BGdSame"),
    "bgd_same": CLAIMS + ("BGdRank", "BGdTest", "BViRead"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed views reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed views files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bgd_return", "bgd_model")}
DIRECT["bgd_return"] = ("polar_select", "bgd_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bgd_result without the bgd_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed views kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bvi_result directly. Compare every inherited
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
