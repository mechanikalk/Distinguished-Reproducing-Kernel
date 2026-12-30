"""Audit line recovery from same-grid deletions.

--build [BLoModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-sign-fraction"))
import check_sign_fraction as supplier
from check_sign_fraction import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-line-positions"
PREFIX = "BLo"
ENTRY, MODEL, RESULT = (NS + n for n in ("blo_return", "blo_model", "BLoResult"))
LEDGER_KEY = "sign_fraction_summary_sha256"
BSD_LEDGER = "4386431974148489f37c60154cfe9791a78d5b281cf360027663555b12bef26a"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "blo_bound": ("bmo_mul", "bq_box_mul", "be_plus"),
    "blo_equal": ("bce_separate",),
    "blo_room": ("blo_bound", "bzk_gather"),
    "blo_loss": ("bsq_delete", "blo_cell", "ba_single"),
    "blo_zero": ("bzk_mark",),
    "blo_face": ("blo_zero", "blo_equal", "zr_real"),
    "blo_lift": ("blo_loss", "blo_equal"),
    "blo_three": ("bp_grid", "bv_add"),
    "blo_sum": ("blo_three", "blo_equal"),
    "blo_take": ("bzk_one", "blo_loss"),
    "blo_exact": ("blo_face", "blo_lift", "blo_sum", "blo_take", "blo_three"),
    "blo_free": ("bu_seed", "bcu_move", "bu_live_closed"),
    "blo_drop": ("bsq_delete", "blo_cell"),
    "blo_balance": ("blo_drop", "blo_three"),
    "blo_scale": ("blo_exact", "bsq_sum", "bsq_face"),
    "blo_step": ("blo_free", "bzk_on", "blo_room"),
    "blo_at": ("bsq_base", "blo_balance", "blo_scale"),
    "blo_common": ("bu_closed", "blo_step", "bv_join", "blo_at"),
    "blo_rank": ("blo_common", "bv_witness"),
    "blo_multiple": ("blo_power", "bhc_assoc"),
    "blo_lower": ("blo_factor", "bq_box_diff"),
    "blo_limit": ("blo_multiple", "blo_lower", "bgb_triangle", "bo_layer"),
    "blo_reverse": ("bsq_reverse", "bgb_list", "bzk_one"),
    "blo_tail": ("blo_reverse", "bgb_region", "bsq_exact", "blo_exact"),
    "blo_direction": ("blo_step", "blo_at", "blo_tail"),
    "blo_escape": ("blo_limit", "be_both", "bce_after"),
    "blo_result": ("bfr_result", "blo_room", "blo_rank", "blo_direction",
                   "blo_escape", "blo_limit", "blo_exact"),
    "blo_return": ("polar_select", "blo_result", NS.removesuffix("RH.") + "hs_member_rule"),
    "blo_model": ("blo_return", "polar_closed", "polar_recover"),
}
LAYER = ("BUMask", "BORepeat", "BUCoeff", COUNT, ROW)
STATEMENTS = {
    "BLoRoom": ("BCeIn", "Within", SUM, MUL),
    "BLoHit": ("BCeIn", "BVAt", "BSqAt", "BVInsert", SUM, MUL),
    "BLoLine": ("BARead", "BLoHit", "BVAt", SUM, MUL),
    "blo_face": LAYER + ("BLoRoom", "BLoLine", "BSqFace", "BCeWide"),
    "blo_exact": LAYER + ("BLoLine", "BSqFace", "BZkOn", "BUPoint", SUM, MUL),
    "blo_free": ("BUClosed", "BUFree", "BULive", "BULine", ROW),
    "BLoDrop": ("BVCell", "BCeIn", "BARead", "BVInsert", SUM, MUL),
    "BLoBalance": ("BLoDrop", "BARead", "BVAt", SUM, MUL),
    "blo_scale": LAYER + ("BUCount", "BLoLine", "BSqCheck", "BFsInside", "BODiv"),
    "BLoAt": ("BLoLine", "BARead", "BLoBalance", "BUCoeff", "BORepeat", "BUCount",
              "BSqCheck", "BFsInside", "BODiv"),
    "BLoChain": ("BUFree", "BULive", "BLoAt", "BUSpan", SUM, ROW),
    "blo_common": ("BUChain", "BVOutside", "BLoChain", "CountDvd"),
    "blo_rank": ("BUIndependent", "BVOutside", "BLoChain", "CountDvd"),
    "blo_limit": LAYER + ("BOTotal", "BAOnes", "Within", "BSqAt", "BGbEight", SUM, MUL),
    "blo_escape": LAYER + ("BVOutside", "BLoLine", "Within"),
    "BLoTail": ("CountPrime", "CountDvd", "BLoLine", "Within", "Smaller", SUM, MUL),
    "blo_direction": ("BUClosed", "BULive", "BUFree", "BVOutside", "BLoAt", "BORepeat",
                      "BUCoeff", "BLoTail", "BOFades"),
    "BLoResult": LAYER + ("BFrResult", "BUIndependent", "BLoChain", "BLoLine", "BSqFace",
                           "BUFree", "BOFades", "BLoTail", "BLoAt", "Within", "BVOutside"),
}
NO_RANK = ("BUIndependent", "BUChain", "BUFree", "BUSpan", "BUClosed", "BUBSD")
UNMEASURED = NO_RANK + ("BOFades", "BOThin", "BUPoint", "BULine", "BSqFace", "BZkMark")
INDEPENDENT = {
    **{n: UNMEASURED for n in ("BLoHit", "BLoLine", "BLoTail", "BLoBalance", "BLoDrop",
                                 "blo_limit", "blo_escape")},
    **{n: NO_RANK + ("BOFades", "BULine") for n in
       ("blo_exact", "blo_scale", "blo_at", "blo_face", "blo_lift", "blo_sum")},
    "blo_balance": NO_RANK + ("BOFades", "BOThin", "BORepeat", "BSqAt", "BUCoeff", "BULine"),
    "blo_free": ("BUIndependent", "BUChain", "BORepeat", "BOThin", "BUCoeff", "BSqAt", "BUBSD"),
    "blo_common": ("BUIndependent", "BOFades", "BUBSD"),
    "blo_rank": ("BOFades", "BUBSD"),
    "blo_direction": ("BUIndependent", "BUBSD"),
    "blo_reverse": NO_RANK + ("BULine", "BLoBalance", "BLoRoom", "BSqFace"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed sign_fraction reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed sign_fraction files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("blo_return", "blo_model")}
DIRECT["blo_return"] = ("polar_select", "blo_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse blo_result without the blo_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed sign_fraction kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bfr_result directly. Compare every inherited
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
