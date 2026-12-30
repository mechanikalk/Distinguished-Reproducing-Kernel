"""Check the strict tangent drop over each old family.

--build [BYsModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gc
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-chord-return"))
import check_chord_return as supplier
from check_chord_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-tangent-drop"
PREFIX = "BYs"
ENTRY, MODEL, RESULT = (NS + n for n in ("bys_return", "bys_model", "BYsResult"))
CORE_ENTRY = NS + "bys_direct"
LEDGER_KEY = "chord_return_summary_sha256"
BSD_LEDGER = "c365a76dd200e4beda626d2f1db74bc85f28db00cb0c48c88bcfa307b6841f1b"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


STATE = NS.removesuffix("RH.")
POWER = STATE + "rpow_at"
DIRECT = {
    "bys_carry": ("byr_shift", "byr_first", "bcu_secant", "bcu_reverse"),
    "bys_action": ("bys_pass", "byr_rotate", "byr_move"),
    "bys_twice": ("bys_carry", "byr_contact", "byr_turn"),
    "bys_transport": ("bys_near_out", "bys_pass"),
    "bys_old": ("bys_pass", "bys_near_out"),
    "bys_small": ("bu_replace", "bu_nested", "bys_near_rev", "bys_include"),
    "bys_start": ("byr_shift", "bcu_quot_switch", "byr_live", "bcu_third"),
    "bys_other": ("byr_first", "bdr_sign", "bcu_third", "bcu_secant"),
    "bys_full": ("bys_action", "byr_move"),
    "bys_next": ("bys_transport", "bys_near_trans", "bys_include"),
    "bys_extend": ("bys_other", "bys_full", "bys_next", "bys_small"),
    "bys_base": ("bys_small", "bys_full", "bys_start"),
    "bys_even": ("bys_extend",),
    "bys_drop": ("bys_base", "bys_even", "bys_action", "bys_twice"),
    "bys_split": ("bys_drop", "bys_action", "byr_both", "byr_unique", "bys_near_out"),
    "bys_all": ("byr_tangent", "byr_live", "bu_replace", "bys_split", "byr_unique"),
    "bys_core": ("bys_all", "bu_span"),
    "bys_direct": ("bys_core", "polar_select", MEMBER),
    "bys_marks": ("byr_marks", "byr_move", "bu_old"),
    "bys_joint": ("byr_joint", "bys_marks", "bys_all", "byr_pick"),
    "bys_common": ("bv_map", "bv_join", "bu_count", NS.removesuffix("RH.") + "an_swap"),
    "bys_together": ("bys_common", "byr_marks", "bu_replace", "byr_change", "byr_chord"),
    "bys_return": ("bys_direct", "byr_core", "byr_joint", "bys_joint", "bys_together", MEMBER),
}
ROUTES = {
    "bys_direct": ("polar_select", "BUFree", "byr_shift", "bys_full", "bys_start", "bys_drop",
                   "bys_all", "bys_action", "bys_small", "bys_twice", "bys_extend", "bys_split"),
    "bys_return": ("bys_direct", "bys_joint", "bys_together", "bys_common", "byr_increment", "bcu_reading", "byq_all", "bu_step"),
    "bys_model": ("bys_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYsNear": (ROW, "BULine"),
    "bys_action": ("BULive", "BUSpan", "BULine", ROW),
    "BYsStep": ("BULine", ROW),
    "BYsSmall": ("BUFree", "BUSpan", "BULive"),
    "BYsPair": ("BYsArm", "BYsCross", "BYsSmall", "BYsNear", "BULine", "BYsStep"),
    "bys_drop": ("BUClosed", "BUFree", "BUSpan", "BCuChord", "BCuQuot", SUM, MUL),
    "BYsCut": ("BUSpan", "BYsNear", "BYsCross"),
    "bys_all": ("BUSpan", "BULine", "BUFree", "BYsCut", ROW),
    "BYsCore": ("BUClosed", "BUFree", "BUSpan", "BULine", "BYsCut", ROW),
    "bys_marks": ("BYrMarks", "BYrTriple", "BYsCut", "BUSpan"),
    "BYsJoint": ("BCuOutput", "BYrMarks", "BCuList", "BUFree", "BYrTriple", "BYrChange",
                 "BVOutside", "BYsCut", "BUSpan", "BULine", POWER),
    "BYsCommon": ("BVLeft", "CountRead", "BUCount", "BCuBalance", "BYrIncrement", ROW, SUM),
    "BYsTogether": ("BYsCut", "BUPoint", "BUFree", "BYrMarks", "BCuList", "BVInsert",
                    "BYsCommon", "BVOutside", "BUSpan", "BULine", SUM, POWER),
    "BYsResult": ("BYrResult", "BYsCore", "BYsJoint", "BYsTogether"),
    "bys_direct": ("BYsCore",),
    "bys_return": ("BYsResult",),
    "bys_model": ("BYsResult",),
}
INDEPENDENT = {
    "bys_direct": ("BUIndependent", "BUBSD", "BUCoeff", "BOTotal", "BOFades", "BOThin",
                   "BUChain", "BVPick", "BCuList", "bys_joint"),
    "bys_action": ("BUFree", "BUChain", "BUCoeff", "BOFades"),
    "bys_other": ("BUClosed", "BUFree", "BUChain", "BUCoeff"),
    "bys_drop": ("BUChain", "BVPick", "BCuList", "BOThin", "BYsCut"),
    "bys_marks": ("BUCoeff", "BOFades", "BOThin", "BYrChange"),
    "bys_common": ("BUFree", "BUIndependent", "BVPick", "BYsCut", "BOThin", "BOFades"),
    "bys_together": ("BUBSD", "BUClaim", "BUIndependent", "bys_return"),
    "bys_joint": ("BUBSD", "BUClaim", "BUIndependent", "bys_return"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed chord return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed chord return files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bys_core without the bys_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed chord return kernel")
    rows, proofs, *_ = json.loads(raw)
    # Retain the predecessor's proof content and replace its three wrappers.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL, supplier.CORE_ENTRY}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    # Each pinned JSON tree is acyclic and remains live until the nested
    # comparisons return. Avoid repeatedly tracing all previous trees.
    enabled = gc.isenabled()
    try:
        gc.disable()
        supplier.check_predecessors(pinned, statements)
    finally:
        if enabled:
            gc.enable()


if __name__ == "__main__":
    points.main(BRANCH)
