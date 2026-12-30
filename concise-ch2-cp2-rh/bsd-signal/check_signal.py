"""Audit prime residues of marked signed totals and later passes.

--build [BSgModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-recovery"))
import check_recovery as supplier
from check_recovery import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-signal"
SAVED = ROOT / "verification/bsd-signal"
PREFIX = "BSg"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsg_return", "bsg_model", "BSgResult"))
LEDGER_KEY = "recovery_summary_sha256"
BSD_LEDGER = "36c7c04a9d5a53db65cb6a959a1f77ab82fb978fdb02df752e5a9369022e2419"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bsg_return": ("polar_select", "bsg_result", "brv_result"),
    "bsg_model": ("bsg_return", "polar_closed", "polar_recover"),
    "bsg_result": ("brv_result", "bsg_seed", "bsg_bridge", "bsg_cube", "bsg_rank", "bsg_build",
                   "bsg_fit", "bsg_gap", "bsg_slices", "bsg_difference", "bsg_moving"),
    "bsg_seed": ("bsg_rank", "bsg_fit", "bsg_many", "bsg_outside", "bmo_reach"),
    "bsg_bridge": ("bsg_claim", "bmo_reach"),
    "bsg_claim": ("bsg_rank", "bo_replace", "bu_reading"),
    "bsg_rank": ("bsg_build", "bsg_fit", "bsg_marks", "bv_pick", "bu_index"),
    "bsg_build": ("bsg_meet", "bv_forget"),
    "bsg_meet": ("bsg_fresh", "bsg_outside", "bmo_after", "bu_replace", "bu_nested"),
    "bsg_fresh": ("bsg_outside", "bsg_supply", "bsg_include", "bsg_fit", "bcu_insert"),
    "bsg_include": ("bsg_cases", "bcu_insert"),
    "bsg_outside": ("bsg_duplicate", "bsg_same_tally", "bv_scan"),
    "bsg_supply": ("bsg_many", "bu_closed"),
    "bsg_fit": ("bsg_gap", "bsg_zero", "bv_witness"),
    "bsg_gap": ("bsg_balance", "bsg_test", "bcu_loss", "bu_reading", "bv_single",
                "bcn_residue_cover", "bcn_average_read"),
    "bsg_test": ("bsg_residue", "bp_even_product", "bp_even_times"),
    "bsg_residue": ("bcn_residue", "bp_even_add"),
    "bsg_cube": ("bcu_joint", "bsg_compare", "bsg_avoid", "bsz_cube", "bsg_moving"),
    "bsg_compare": ("bsg_equal", "bsg_separate", "bsg_all", "bsg_gap", "bsg_same_tally", "bp_odd_one"),
    "bsg_separate": ("bcu_avoid", "bv_cell_move"),
    "bsg_equal": ("bcu_loss", "bv_single"),
    "bsg_all": ("bsg_fit", "bsg_move", "bcu_insert"),
    "bsg_avoid": ("bsg_many", "bsg_cases"),
    "bsg_many": ("bu_span", "bu_replace", "bu_nested", "bpo_move", "bcu_insert"),
    "bsg_moving": ("bsg_slices", "bsg_late", "bsl_first", "bsl_prime", "bv_keep"),
    "bsg_late": ("bsg_late_unit", "bsg_late_total"),
    "bsg_slices": ("bsg_later", "bsl_active", "bk_unit", "bsl_seed"),
    "bsg_difference": ("bsg_later", "bmo_read", "bsl_active", "bsl_seed"),
    "bsg_later": ("bsg_lower", "bsg_negative"),
    "bsg_lower": ("bsg_factor", "bsg_subtract", "bsl_total", "bk_sum"),
    "bsg_factor": ("bsl_pass", "brv_scale"),
    "bsg_subtract": ("bmo_loss_div", "brv_bound", "bo_replace", "bk_sum"),
    "bsg_negative": ("bk_cancel", "bk_unit", "bk_sign", "bk_earlier"),
}
STATEMENTS = {
    "bsg_return": ("BSgResult",), "bsg_model": ("BSgResult",),
    "BSgResult": ("BRvResult", "BSgSeed", "BUBSD", "BSgClaim", "BSgCube", "BSgBuild",
                  "BSgRealize", "BSgMoving", "BRvCross", "BMoGap", "BSlSlice", "BSgFit", "BSgAt",
                  "BUIndependent", "BVPick", "BUCoeff", "BOFades", "BUMask", "BORepeat",
                  "BODiv", "BCuList", "BVOutside", "BPEven", COUNT, POWER, MUL, SUM),
    "BSgSeed": ("BSgRealize", "BCuList", "BSgFit", "BSgFresh", "BUFree", "BUSpan", "BPoAt", "BUCoeff"),
    "BSgClaim": ("BUCoeff", "BORepeat", "BSgRealize", "BOThin"),
    "BSgRealize": ("BSgBuild", "BSgFit"),
    "BSgBuild": ("BUPoint", "BSgMeet", "BUSpan", "BVInsert"),
    "BSgMeet": ("BUPoint", "BUSpan", "BPoAt", "BSgFresh"),
    "BSgFresh": ("BUPoint", "BCuList", "BSgFit", "BVInsert"),
    "BSgFit": ("BVOutside", "BSgAt"),
    "BSgAt": ("BVTally", "CountDvd", "BSpSlice", "BOTotal", "BPEven", MUL, SUM),
    "BSgCompare": ("BVMarked", "BVInsert", "BVTally", "BSgAt"),
    "BSgCube": ("BVPick", "BCuCorners", "BCuList", "BSgInside", "BCuFresh", "BSgCompare",
                "BVOutside", "BSzGrid", "BInStack", "BORepeat", "BSgMoving", "BUCoeff", POWER),
    "BSgInside": ("BUFree", "BUSpan", "BPoAt", "BULive"),
    "BSgMoving": ("BSlFirst", "BACovers", "BOFades", "BOTotal", "BSlSlice", "Smaller", "Whole", MUL, SUM),
    "bsg_bridge": ("BUBSD", "BSgClaim", "BUMask", POWER),
    "bsg_rank": ("BUIndependent", "BSgRealize", "BUCoeff", "BORepeat"),
    "bsg_build": ("BSgBuild", "BVPick", "BUCoeff"),
    "bsg_meet": ("BUFree", "BSgMeet", "BUChain"),
    "bsg_fit": ("BSgFit", "BUCoeff", "BCuList", "BORepeat"),
    "bsg_gap": ("BSgAt", "BPEven", "BVOutside", "BCuList", SUM),
    "bsg_residue": ("BPEven", "BOTotal", "BSpSlice", MUL, SUM),
    "bsg_avoid": ("BSgInside", "BCuList", "BCuFresh", "BUFree"),
    "bsg_slices": ("BSlSlice", "BRvCross", "BOFades", "BUCoeff", SUM),
    "bsg_difference": ("BMoGap", "BODiv", "BSlSlice", "BRvCross", "BOFades", POWER),
    "bsg_later": ("BOFades", "BRvCross", "BOData"),
    "bsg_lower": ("BOFades", "BOData", "BOTotal", MUL, SUM),
    "bsg_late": ("BSlSlice", "BACovers", "BOTotal", "Smaller", MUL),
}
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + GROWTH + ("BUFree", "BMoMeet", "BUInterval", "BORepeat") for n in
       ("BSgRealize", "BSgBuild", "BSgMeet", "BSgFresh", "BSgFit", "BSgAt", "BSgCompare")},
    **{n: RANK + GROWTH + ("BUFree", "BMoMeet") for n in
       ("bsg_fit", "bsg_gap", "bsg_residue", "bsg_test", "bsg_compare", "bsg_equal")},
    **{n: TEST + CLAIMS for n in ("bsg_rank", "bsg_build", "bsg_meet", "bsg_fresh", "bsg_many", "bsg_avoid")},
    **{n: CURVE + ("BUFree", "BSgFit", "BSgRealize") for n in
       ("BSgMoving", "bsg_lower", "bsg_later", "bsg_negative", "bsg_late")},
    **{n: RANK + ("BUFree", "BSgFit", "BSgRealize") for n in
       ("bsg_slices", "bsg_difference", "bsg_moving")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed recovery reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed recovery files")
    return sources


DIRECT = {
    "bsg_return": ("polar_select", "bsg_result"),
    "bsg_result": ROUTES["bsg_result"],
    "bsg_bridge": ROUTES["bsg_bridge"],
    "bsg_claim": ROUTES["bsg_claim"],
    "bsg_rank": ROUTES["bsg_rank"],
    "bsg_meet": ROUTES["bsg_meet"],
    "bsg_fresh": ROUTES["bsg_fresh"],
    "bsg_gap": ROUTES["bsg_gap"],
    "bsg_cube": ROUTES["bsg_cube"],
    "bsg_compare": ROUTES["bsg_compare"],
    "bsg_moving": ROUTES["bsg_moving"],
    "bsg_later": ROUTES["bsg_later"],
    "bsg_lower": ROUTES["bsg_lower"],
    "bsg_difference": ROUTES["bsg_difference"],
    "bsg_slices": ROUTES["bsg_slices"],
}


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bsg_result without the bsg_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed recovery kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls brv_result directly. Compare every inherited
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
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
