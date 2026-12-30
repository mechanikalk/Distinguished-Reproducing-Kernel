"""Check the two translations on the same cubic.

--build [BYrModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-square-mass"))
import check_square_mass as supplier
from check_square_mass import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-chord-return"
PREFIX = "BYr"
ENTRY, MODEL, RESULT = (NS + n for n in ("byr_return", "byr_model", "BYrResult"))
CORE_ENTRY = NS + "byr_direct"
LEDGER_KEY = "square_mass_summary_sha256"
BSD_LEDGER = "cf375c2713958fd808af392ac4a78c86a59b26812a90df3e8ee5a02e36d81e8f"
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
    "byr_first": ("byr_chord", "bdr_sign", "byr_flip"),
    "byr_product": ("bcu_quot_test", "bcu_quot_step", "bcu_quot_switch", "bp_line_gap"),
    "byr_ord": ("byr_ord_gap", "byr_ord_sum"),
    "byr_shift": ("byr_product", "byr_ord", "byr_slope", "byr_turn"),
    "byr_both": ("bdr_sign", "byr_first", "byr_shift", "byr_contact", "broot_blank"),
    "byr_side_step": ("byr_side_at", "byr_link", "byr_both"),
    "byr_stop": ("byr_side_step", "byr_unique", "broot_line", "bu_seed"),
    "byr_every": ("byr_live", "byr_stop", "bu_replace", "bpo_tangent_line"),
    "byr_separate": ("byr_tangent", "byr_shift", "byr_miss", "byr_stop"),
    "byr_triple": ("bcu_double", "bcu_lift", "byr_live", "byr_miss", "byr_separate"),
    "byr_members": ("bcu_exchange", "bcu_extend"),
    "byr_marks": ("byr_members", "byr_pair", "byr_inside"),
    "byr_next": ("byr_triple", "byr_marks", "byr_pick"),
    "byr_core": ("byr_chain", "byr_count", "byr_every", "byr_marks"),
    "byr_direct": ("byr_core", "polar_select", MEMBER),
    "byr_increment": ("bl_rest_data", "bl_index", "bl_data", "bo_exists"),
    "byr_change": ("bcu_loss_count", "byr_increment", "bcu_balance", "bv_join", "bu_count"),
    "byr_joint": ("byr_next", "bcu_output", "byr_change"),
    "byr_return": ("byr_direct", "byq_core", "byq_joint", "byr_joint", MEMBER),
}
ROUTES = {
    "byr_direct": ("polar_select", "BUFree", "byr_chain", "byr_product", "byr_stop",
                   "byr_separate", "byr_mirror", "byr_triple", "byr_members", "byr_count"),
    "byr_return": ("byr_direct", "byr_increment", "bcu_reading", "byq_all", "bu_step"),
    "byr_model": ("byr_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYrBack": ("BUPoint", "BULine"),
    "byr_shift": ("BCuChord", "BCuQuot", "BULine", SUM, MUL, ROW),
    "byr_stop": ("BUMask", "BUClosed", "BUPoint", "BUFree", "BYrBack"),
    "byr_every": ("BUClosed", "BUFree", "BUSpan", "BUPoint", "BULine"),
    "byr_separate": ("BUFree", "BUClosed", "BCuChord", SUM, ROW),
    "BYrTriple": ("BVInsert", "BCuSide", ROW),
    "BYrMarks": ("BUPoint", "BUFree", "BYrTriple", "BUSpan", "BVInsert", SUM),
    "byr_count": ("BVPick", "BYrMarks", "BCuList", POWER, SUM),
    "BYrCore": ("BUFree", "BUChain", "BUSpan", "BULine", "BYrMarks", "BCuMember", POWER),
    "BYrIncrement": ("BUCoeff", "BORepeat", "BOTotal", "BLWeight", "BLRest", "BOScan", SUM),
    "BYrChange": ("BVLeft", "CountRead", "BUCount", "BCuBalance", "BYrIncrement", SUM),
    "BYrJoint": ("BCuOutput", "BYrMarks", "BCuList", "BUFree", "BYrTriple", "BYrChange", "BVOutside", POWER),
    "BYrResult": ("BYqResult", "BYrCore", "BYrJoint"),
    "byr_direct": ("BYrCore",),
    "byr_return": ("BYrResult",),
    "byr_model": ("BYrResult",),
}
INDEPENDENT = {
    "byr_direct": ("BUIndependent", "BUBSD", "BUCoeff", "BOTotal", "BOFades", "BOThin", "byr_joint"),
    "byr_shift": ("BUFree", "BUChain", "BUCoeff", "BUClosed", "BOFades"),
    "byr_stop": ("BUChain", "BVPick", "BCuList", "BOThin"),
    "byr_change": ("BUFree", "BUIndependent", "BUChain", "BVPick", "BOThin", "BOFades", "BYrTriple"),
    "byr_joint": ("BUBSD", "BUClaim", "BUIndependent", "byr_return"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed square mass reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed square mass files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byr_core without the byr_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed square mass kernel")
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
