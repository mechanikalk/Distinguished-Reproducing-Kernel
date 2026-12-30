"""Audit the ordered rational chords and the local column counts.

--build [BCuModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-spacing"))
import check_spacing as supplier
from check_spacing import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-cube"
SAVED = ROOT / "verification/bsd-cube"
PREFIX = "BCu"
ENTRY, MODEL, RESULT = (NS + n for n in ("bcu_return", "bcu_model", "BCuResult"))
LEDGER_KEY = "spacing_summary_sha256"
BSD_LEDGER = "de00b546f7524656d9329d6c0a08b463f75d5a8219890f4a98cc17bbe8aad28d"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

POWER = NS.removesuffix("RH.") + "rpow_at"
JOINT = NS.removesuffix("RH.")
ROUTES = {
    "bcu_return": ("polar_select", "bcu_result", "bsp_result"),
    "bcu_model": ("bcu_return", "polar_closed", "polar_recover"),
    "bcu_result": ("bv_pick", "bcu_joint", "bcu_control"),
    "bcu_control": ("bu_example", "bcu_double", "bcu_output"),
    "bcu_joint": ("bcu_output", "bcu_count", "bcu_loss_count", "bcu_swap", "bcu_balance",
                  "bcu_points", "bcu_reading", "bcu_signed"),
    "bcu_count": ("bcu_double", "bcu_inside", "bcu_pick", JOINT+"ri_double", JOINT+"rpow_succ"),
    "bcu_double": ("bcu_reverse", "bcu_lift", "bcu_anchor", "bcu_outside"),
    "bcu_lift": ("bcu_recover", "bcu_secant", "bcu_third", "bcu_insert"),
    "bcu_secant": ("bp_slope", "bcu_quot_switch", "bcu_quot_test"),
    "bcu_quot_switch": ("bcu_quot_gap", "bcu_quot_step"),
    "bcu_recover": ("bcu_tangent", "bcu_slope", "bcu_intercept", "bp_ordinate"),
    "bcu_tangent": ("bcu_contact", "bcu_returning", "bcu_smooth"),
    "bcu_anchor": ("bcu_returning", "bcu_contact", "bcu_smooth"),
    "bcu_smooth": ("bu_mask",),
    "bcu_swap": ("bcu_exchange", "bcu_extend", "bcu_free", "bcu_lines"),
    "bcu_exchange": ("bu_replace", "bu_nested", "bcu_span", "bcu_outside"),
    "bcu_loss_count": ("bcu_loss", "bcu_avoid", "bcu_remove", "bv_pair", "bv_seen"),
    "bcu_reading": ("bcu_trace", "bu_prime", "be_finite", "bb_unique", "be_column_multiple",
                    "bo_replace", "bu_omit"),
    "bcu_balance": ("bl_cut", "bl_prime", "bcu_weight", "bu_reading"),
    "bcu_signed": ("bsp_witness", "bsp_split"),
}
STATEMENTS = {
    "bcu_return": ("BCuResult",), "bcu_model": ("BCuResult",),
    "BCuResult": ("BSpResult", "BCuControl", "Whole", "BUMask", "BUIndependent", "BVPick", "BCuJoint"),
    "BCuControl": ("BUPoint", "BUFree", "BUSpan", "BCuDouble", "BCuList", "BUMask", POWER,
                   "BCuOutput", SUM),
    "BCuJoint": ("BCuCorners", "BCuList", "BCuMember", "BUPoint", "BCuOutput", POWER, SUM),
    "BCuOutput": ("BCuGrid",
                 "CountPrime", "CountDvd", "BCuReading", "BOFades", "BUCoeff", "BSpSame",
                 SUM, MUL),
    "BCuChord": ("BUPoint", "BPLineAt", "ZRational", SUM, MUL),
    "BCuSide": ("BCuChord",),
    "BCuList": ("BUPoint", "BCuFresh", "BVInsert", SUM),
    "BCuCorners": ("BUPoint", "BUFree", "BUSpan", "BVInsert", "BCuDouble", SUM),
    "BCuDouble": ("BCuSide", "BVInsert"),
    "BCuMember": ("BVPick",),
    "BCuGrid": ("CountDvd", "BVLeft", "CountRead", "BUCount", "BCuBalance", SUM, MUL),
    "BCuTrace": ("BVLeft", "CountRead", SUM, MUL),
    "BCuReading": ("CountDvd", "BCuTrace", "BBEdges", "BOData", "BOAgree", "BOFades", "BUCoeff"),
    "BCuBalance": ("BORepeat", "BLWeight", "BOTotal", "BLRest", "BOScan", "BLIndex", SUM),
    "bcu_count": ("Whole", "BUMask", "BVPick", "BCuCorners", "BCuList", POWER, SUM),
    "bcu_exchange": ("BUClosed", "BUFree", "BUSpan", "BCuChord"),
    "bcu_swap": ("BCuCorners", "BCuMember"),
    "bcu_loss_count": ("BCuList", "BVOutside", "BVLeft", "CountRead", "BUCount"),
    "bcu_trace": ("BCuTrace", "BUCoeff", "BUCount", "CountRead"),
    "bcu_signed": ("BCuGrid", "BSpSame", "BOFades", "BUCoeff"),
}
CLAIMS = supplier.CLAIMS + ("BCuJoint",)
GROWTH = supplier.GROWTH + ("BCuBalance", "BCuReading")
ORDER = ("BOFades", "BOThin", "BORepeat", "BUCoeff", "BLWeight", "BUBSD", "BUClaim")
PICKS = ("BUChain", "BUIndependent", "BUFree", "BUAdvance", "BVPick", "BCuMember")
GEOMETRY = ORDER + ("BUCount", "BUHit", "BVLeft", "BCuTrace")
INDEPENDENT = {
    "BCuChord": GEOMETRY + PICKS,
    "BCuList": GEOMETRY + PICKS,
    "BCuSide": GEOMETRY + PICKS,
    "BCuCorners": GEOMETRY + ("BCuList", "BCuMember", "BVPick", POWER),
    "BCuTrace": ORDER + PICKS + ("BUCount", "BCuCorners"),
    "bcu_secant": GEOMETRY + PICKS + ("BUMask",),
    "bcu_recover": GEOMETRY + PICKS,
    "bcu_count": GEOMETRY + ("BCuMember",),
    "bcu_swap": GEOMETRY + ("BCuList", POWER),
    "bcu_loss": ORDER + PICKS,
    "BCuOutput": PICKS + ("BCuCorners", "BCuList", "BCuMember"),
    "bcu_output": PICKS + ("BCuCorners", "BCuMember"),
    "bcu_control": ("BUClaim", "BUIndependent", "BCuCorners", "BCuMember"),
    "bcu_reading": PICKS + ("BCuCorners", "BCuJoint", "BUClaim"),
    "bcu_balance": PICKS + ("BOFades", "BCuCorners", "BCuTrace"),
    "bcu_signed": PICKS + ("BCuMember", "BCuJoint"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed spacing reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed spacing files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed spacing kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
