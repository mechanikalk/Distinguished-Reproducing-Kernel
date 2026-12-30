"""Check the intersection of two spans and exchange of free directions.

--build [BYxModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-layer-mass"))
import check_layer_mass as supplier
from check_layer_mass import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-exchange"
PREFIX = "BYx"
ENTRY, MODEL, RESULT = (NS + n for n in ("byx_return", "byx_model", "BYxResult"))
CORE_ENTRY = NS + "byx_direct"
LEDGER_KEY = "layer_mass_summary_sha256"
BSD_LEDGER = "723745dd437ec2f13222b516848eab5e22e5b14a449effd8a164d3f29affbe36"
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
DIRECT = {
    "byx_translate_seed": ("bys_pass", "byr_rotate"),
    "byx_translate_old": ("bys_pass", "byr_rotate"),
    "byx_translate": ("bys_action", "byx_translate_seed", "byx_translate_old", "bu_span"),
    "byx_coordinate": ("byx_translate", "bys_near_trans", "bys_near_rev", "bu_span"),
    "byx_end_start": ("byr_tangent", "byr_unique", "bys_base"),
    "byx_end_more": ("bys_full", "bys_other", "bys_small", "bys_next"),
    "byx_step": ("byx_last", "byx_end_start", "byx_end_more", "byx_more"),
    "byx_disjoint": ("byx_step", "bys_action", "byx_outside", "byx_seed"),
    "byx_intersect": ("byx_translate", "byx_incl", "byr_rotate"),
    "byx_single": ("byx_disjoint", "bys_core", "byx_incl"),
    "byx_lift": ("byx_coordinate", "byx_intersect", "byx_near", "bu_nested"),
    "byx_free": ("byx_single", "byx_lift"),
    "byx_restrict": ("byx_free", "byx_translate", "byx_incl"),
    "byx_pair": ("byx_restrict", "bu_span"),
    "byx_exchange": ("byx_pair",),
    "byx_add": ("byx_intersect", "byx_free", "bu_more", "bu_closed"),
    "byx_split": ("byx_restrict", "bu_more", "bu_index"),
    "byx_core": ("byx_coordinate", "byx_free", "byx_pair", "byx_exchange", "byx_commute", "byx_add", "byx_split"),
    "byx_direct": ("polar_select", "byx_core", MEMBER),
    "byx_wide": ("bce_wide", "byp_sub", "byp_effect", "byp_hit", "bsl_endpoint", "bzk_extend", "bzk_seed"),
    "byx_signal": ("byx_wide", "byp_effect", "bsl_endpoint", "bo_layer", "bu_reading"),
    "byx_tail": ("byx_signal", "byp_fades", "bv_join", "bv_map"),
    "byx_recur": ("byx_signal", "bv_join"),
    "byx_uniform": ("byx_recur", "byx_common", "bv_witness", "bv_join", "byx_signal"),
    "byx_rank": ("byx_split", "byx_add", "byx_uniform", "byp_span", "bzk_lift", "bzk_restore"),
    "byx_joint": ("byp_core", "byp_across", "byx_wide", "byx_rank", "byx_tail", "byx_uniform", "byx_recur"),
    "byx_return": ("byx_direct", "byx_joint", "byw_core", "byw_joint", MEMBER),
}
ROUTES = {
    "byx_direct": ("polar_select", "byx_free", "byx_end_more", "byx_lift", "byx_step", "byx_add",
                   "byx_split", "byx_exchange", "BUChain", "BUFree", "bys_pass", "bys_action"),
    "byx_rank": ("byx_add", "byx_split", "byx_disjoint", "byx_uniform", "byp_hit", "byp_effect", "byx_recur"),
    "byx_joint": ("BYxClear", "BYxExact", "byx_tail", "byx_rank", "byp_fades", "byx_signal", "byp_across"),
    "byx_return": ("byx_direct", "byx_joint", "byw_joint", "BUBSD", "BUClaim", "bu_step"),
    "byx_model": ("byx_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "byx_disjoint": ("BULive", "BUClosed", "BUSpan", "BUFree", "BUMask"),
    "byx_lift": ("BUClosed", "BULive", "BUSpan", "BUFree"),
    "byx_free": ("BUFree", "BUSpan", "BUClosed", "BULive"),
    "byx_intersect": ("BUSpan", "BUClosed"),
    "byx_coordinate": ("BUClosed", "BYsNear", "BUSpan", ROW),
    "byx_pair": ("BUFree", "BUSpan", "BUClosed", "BULive"),
    "byx_add": ("BUChain", "BUClosed", SUM),
    "byx_split": ("BUChain", "BUClosed", SUM, COUNT),
    "BYxCore": ("BUFree", "BUChain", "BUSpan", "BUClosed", "BYsNear", SUM, COUNT),
    "byx_direct": ("BYxCore",),
    "BYxMeet": ("BZkRead", "BYpHit"),
    "BYxClear": ("BYxMeet", "BYpRead", "Within", COUNT, ROW),
    "BYxUniform": ("BYxClear", "BVOutside", "Box", COUNT),
    "BYxExact": ("BYxMeet", "BZkRead", "BUPoint", "BYpRead", "BOTotal", "Box", MUL),
    "byx_tail": ("BORepeat", "BUCoeff", "BOFades", "BYxClear", "BVOutside", "BZkRead", "BUPoint"),
    "byx_uniform": ("BORepeat", "BUCoeff", "BYpAcross", "BYxUniform", "BZkBox"),
    "byx_rank": ("BORepeat", "BUCoeff", "BYxUniform", "BYpSpan", "BZkChain", "BUIndependent", SUM),
    "BYxJoint": ("BUCoeff", "BORepeat", "BYxUniform", "BYxClear", "BYxMeet", "BYxExact",
                 "BUIndependent", "BOFades", "BYpSpan", "BZkChain", "BVOutside", "BYpRead"),
    "BYxResult": ("BYwResult", "BYxCore", "BYxJoint"),
    "byx_return": ("BYxResult",),
    "byx_model": ("BYxResult",),
}
INDEPENDENT = {
    "byx_direct": ("BOFades", "BOThin", "BUCoeff", "BUIndependent", "BUBSD", "BYxJoint"),
    "byx_lift": ("byx_single", "byx_disjoint", "BYxOrbit"),
    "byx_translate": ("BUFree", "BUIndependent", "BYxOrbit"),
    "BYxMeet": ("BUPoint", "BUFree", "BUIndependent", "BOFades", "BOThin"),
    "BYxClear": ("BUPoint", "BUFree", "BUIndependent", "BOFades", "BOThin"),
    "BYxUniform": ("BUPoint", "BUFree", "BUIndependent", "BOFades", "BOThin"),
    "byx_wide": ("BUFree", "BUIndependent", "BOFades", "BOThin", "BUCoeff"),
    "byx_uniform": ("BUIndependent", "BOFades", "BOThin", "byx_tail"),
    "byx_rank": ("BOFades", "BOThin", "byx_tail", "BUBSD"),
    "byx_tail": ("BUIndependent", "byx_rank", "BYxUniform", "byx_split"),
    "byx_joint": ("BUBSD", "BUClaim", "BUStep"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed layer mass reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed layer mass files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byx_core without the byx_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed layer mass kernel")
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
