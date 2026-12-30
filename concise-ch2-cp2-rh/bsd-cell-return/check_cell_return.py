"""Audit recovery of rational points from marked cells and signed totals.

--build [BCeModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-uniform-loss"))
import check_uniform_loss as supplier
from check_uniform_loss import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-cell-return"
PREFIX = "BCe"
ENTRY, MODEL, RESULT = (NS + n for n in ("bce_return", "bce_model", "BCeResult"))
LEDGER_KEY = "uniform_loss_summary_sha256"
BSD_LEDGER = "c6a7613c83eec3607aaa1f669c30b24cc5a5819f959ff9b168479663d06a9b31"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bce_clear": ("bce_box", "whole_mul", "cd_mul"),
    "bce_wide": ("bce_after", "bv_join", "bv_map"),
    "bce_seen": ("bq_grid", "bv_reduce"),
    "bce_same": ("bce_separate", "bq_cell_unique"),
    "bce_hit": ("bce_scale", "bgd_lift", "bu_clear", "bv_hit"),
    "bce_pole": ("bce_disjoint", "bpo_either"),
    "bce_code": ("bce_cell_test", "bce_pole", "bpo_move", "by_div"),
    "bce_gate": ("bce_search", "bce_signed", "bce_code"),
    "bce_marks": ("bce_seen", "bce_same", "bce_count", "bce_member"),
    "bce_split": ("bce_marks", "bqt_split", "bu_decide"),
    "bce_zero": ("bce_hit", "bce_seen", "bt_take"),
    "bce_read": ("bce_split", "bce_zero", "bce_balance", "bgd_jump", "bu_reading"),
    "bce_fit": ("bce_read", "bce_supply"),
    "bce_tally": ("bqt_split", "bce_balance", "bu_reading", "bgd_jump", "ba_single"),
    "bce_transfer": ("bcv_inject", "bce_hit", "bce_same", "bce_seen", "bv_cell_same"),
    "bce_live": ("bcv_live", "bt_pick", "bce_seen", "bce_hit"),
    "bce_common": ("bce_prime", "bce_gate", "bce_tally", "bce_transfer", "count_bound_antisymm"),
    "bce_mono": ("bce_prime", "bce_extend", "bce_transfer"),
    "bce_many": ("bpo_first", "bpo_span", "bsg_many", "bce_cover", "bce_full", "bce_transfer"),
    "bce_first": ("bce_common", "bce_many", "bce_live", "bpo_one"),
    "bce_freedom": ("bu_begin", "bu_seed", "bu_replace", "bu_more"),
    "bce_pick": ("bce_fit", "bce_list", "bce_restore", "bv_forget"),
    "bce_uniform": ("bv_pick", "bex_list", "bce_trial", "bce_cover", "bce_pick"),
    "bce_rank": ("bce_uniform", "bce_prime", "bce_pick", "bv_forget"),
    "bce_result": ("bul_result", "bce_wide", "bce_hit", "bce_read", "bce_fit", "bce_freedom",
                   "bce_common", "bce_mono", "bce_pick", "bce_first", "bce_many", "bce_rank"),
    "bce_return": ("polar_select", "bce_result", "bul_result"),
    "bce_model": ("bce_return", "polar_closed", "polar_recover"),
}
RECORD = ("BCeResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
STATEMENTS = {
    "BCeIn": ("Box", "Within", COUNT, MUL, ROW),
    "BCeWide": ("Smaller", MUL, SUM),
    "bce_same": ("BCeIn", "BCeWide", "BVCell", ROW),
    "bce_hit": ("BCeIn", "BCeWide", "BVCell", "BUHit", "BUPoint", "Box", "CountPrime"),
    "BCeList": ("BCeIn", "BCuFresh", "BVInsert", SUM),
    "BCeMiss": ("BVMarked", "BUHit"),
    "BCeFit": ("BARead", "BGdJump", SUM),
    "bce_read": ("BCeMiss", "CountRead", "BCeList", "BARead", "BGdJump", "BORepeat", "BUCoeff",
                 "BOTotal", "BUMask", "BUPoint", "CountDvd", "BCeWide", SUM, MUL, ROW),
    "bce_fit": ("BCeList", "BCeFit", "BCeWide", "BORepeat", "BUCoeff", "BOTotal", "BUPoint"),
    "BCeGate": ("BCeIn", "BPoAt"),
    "bce_gate": ("BCeGate", "BVMarked", "BCeWide", "CountPrime", MUL),
    "BCeTally": ("BVMarked", "BUHit", "CountRead", MUL),
    "bce_tally": ("BCeFit", "BCeTally", "BORepeat", "BOTotal", "BUCoeff", "BUMask", "BVMarked", ROW),
    "bce_transfer": ("BCeIn", "BCeTally", "BCeWide", "CountPrime", "Within"),
    "BCeTotal": ("BCeFit", "BCeGate", "BCeTally", "BCeWide", "BORepeat", "BUCoeff", "BOTotal", ROW),
    "bce_common": ("BCeTotal", "BUMask", "Box", "CountPrime"),
    "bce_mono": ("BCeTotal", "BUMask", "Within"),
    "BCePositive": ("BCeFit", "BCeGate", "BCeWide", "BOTotal", "CountPrime", "CountDvd", ROW),
    "bce_first": ("BCePositive", "BUIndependent", "BORepeat", "BUCoeff", "BUMask", SUM),
    "bce_many": ("BCeTotal", "BUIndependent", "BUMask", "Within", SUM),
    "BCeTrial": ("BUFree", "BUSpan", "BVInsert", SUM),
    "bce_freedom": ("BCeTrial", "BUIndependent"),
    "bce_pick": ("BCeTrial", "BCeFit", "BCeIn", "BVPick", "BORepeat", "BUCoeff", "BOTotal"),
    "bce_uniform": ("BCeTrial", "BCeFit", "BCeIn", "BUIndependent", "BORepeat", "BUCoeff", "BOTotal"),
    "bce_rank": ("BCeTrial", "BCeFit", "BCeIn", "BUIndependent", "BORepeat", "BUCoeff", "BOTotal"),
    "BCeResult": ("BUlResult", "BUIndependent", "BUCoeff", "BUMask", "BUPoint", "BUHit",
                  "BCeTrial", "BCeList", "BCeFit", "BCeMiss", "BCeTotal", "BCePositive", "BVPick"),
    "bce_return": RECORD,
    "bce_model": RECORD,
}
NO_FADING = ("BUClaim", "BUBSD", "BOFades", "BOThin")
NO_RANK = NO_FADING + ("BUIndependent", "BUAdvance", "BUFree", "BVPick")
NO_EQUATION = NO_RANK + ("BUPoint", "BUError", "BUHit", "BUCoeff", "BUMask")
INDEPENDENT = {
    **{n: NO_EQUATION for n in ("BCeIn", "BCeWide", "BCeGate", "bce_gate", "bce_marks", "bce_same")},
    **{n: NO_RANK for n in (
        "bce_hit", "bce_read", "bce_fit", "bce_tally", "bce_transfer", "bce_live",
        "bce_common", "bce_mono", "bce_full", "BCeFit", "BCeTotal", "BCePositive",
    )},
    **{n: NO_FADING for n in ("bce_first", "bce_many", "bce_rank", "bce_uniform", "bce_pick")},
    "bce_freedom": NO_FADING + ("BORepeat", "BUCoeff", "BOTotal", "BUHit", "BVPick"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed uniform_loss reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed uniform_loss files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bce_return", "bce_model")}
DIRECT["bce_return"] = ("polar_select", "bce_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bce_result without the bce_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed uniform_loss kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bul_result directly. Compare every inherited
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
