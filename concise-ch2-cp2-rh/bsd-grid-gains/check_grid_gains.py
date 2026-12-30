"""Check growth of recoverable subsets of the original prime grid.

--build [BYgModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-doubling-tail"))
import check_doubling_tail as supplier
from check_doubling_tail import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-grid-gains"
PREFIX = "BYg"
ENTRY, MODEL, RESULT = (NS + n for n in ("byg_return", "byg_model", "BYgResult"))
CORE_ENTRY = NS + "byg_direct"
LEDGER_KEY = "doubling_tail_summary_sha256"
BSD_LEDGER = "fe85de25d8f6a72496d8e69a002d5fb85f9ae0be01e04355863a10e00e7105ca"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


POWER = NS.removesuffix("RH.") + "rpow_at"
DIRECT = {
    "byg_pack": ("bce_member", "bzk_extend"),
    "byg_count": ("bye_end", "bye_scan", "bb_hit"),
    "byg_limit": ("bce_marks", "bcv_inject", "bv_hit"),
    "byg_supply": ("bhw_max", "bce_wide", "bgd_jump", "bye_end"),
    "byg_pull": ("byg_use",),
    "byg_force": ("byg_pull", "read_no_back"),
    "byg_needed": ("byg_force",),
    "byg_local": ("byg_count", "byg_needed", "byg_limit", "byg_gain", "bye_point"),
    "byg_rigid": ("byg_local", "bzk_extend"),
    "byg_late": ("byg_supply", "bye_point"),
    "byg_one": ("byg_late", "byg_insert"),
    "byg_insert": ("byg_add",),
    "byg_fresh": ("byg_rigid", "byg_one", "byg_often"),
    "byg_meet": ("bye_window", "bzk_gather"),
    "byg_test": ("byg_fresh", "byg_meet", "byg_one", "byg_often"),
    "byg_add": ("bsr_join", "byg_gain", "byg_sub", "byg_list"),
    "byg_recover": ("byg_rigid", "bye_window"),
    "byg_lists": ("bpo_order", "bu_replace", "bsr_copy", "bex_list"),
    "byg_room": ("byg_add", "byg_gather", "byg_late"),
    "byg_increase": ("byg_room", "byg_lists", "bzk_span"),
    "byg_units": ("byg_clip", "byg_often"),
    "byg_step": ("byg_increase", "byg_recover", "byg_test", "byg_units", "bzk_step"),
    "byg_scale": ("byg_step", "byg_increase", "byg_recover", "byg_units"),
    "byg_chain": ("byg_step",),
    "byg_rank": ("byg_chain", "bzk_lift", "bzk_restore"),
    "byg_fixed": ("byg_count", "bye_end", "bgd_jump"),
    "byg_plain": ("byg_count", "byg_gain", "bye_point", "byg_limit"),
    "byg_transfer": ("byg_fixed",),
    "byg_core": ("byg_transfer", "byg_fixed", "byg_plain", "byg_scale", "byg_rank", "byg_chain", "byg_fresh", "byg_supply"),
    "byg_direct": ("polar_select", "byg_core", MEMBER),
    "byg_stop": ("broot_line", "byg_count", "byg_needed", "byg_sub"),
    "byg_pin": ("byg_insert",),
    "byg_compare": ("byg_pin", "byg_increase", "byg_stop"),
    "byg_demo": ("byg_compare",),
    "byg_return": ("byg_direct", "byf_core", "bye_core", "byg_demo", "broot_result", MEMBER),
}
ROUTES = {
    "byg_direct": ("byg_rank", "byg_scale", "byg_fresh", "byg_needed",
                   "byg_count", "bye_end", "bce_marks", "bcv_inject", "bv_hit", "byg_supply",
                   "BUIndependent", "BUCoeff", "BORepeat", "BOTotal", "BGdJump"),
    "byg_rank": ("byg_force", "byg_increase", "byg_recover", "byg_rigid", "bsr_copy"),
    "byg_return": ("BYfResult", "byf_all", "byf_pair", "BUClaim", "BUBSD", "BOFades"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUChain", "BUAdvance", "BZkStep", "BZkChain")
INDEPENDENT = {
    **{n: CLAIMS + RANK + ("BZkBox", "BUSpan", "BULive", "BUPoint", "BVPick", "BVLeft")
       for n in ("BYgPack", "BYgGain", "BYgGrid", "BYgOften", "BYgOne", "BYgPair",
                 "BYgStep", "BYgChain", "byg_force", "byg_needed")},
    "byg_rigid": CLAIMS + RANK + ("BVLeft", "BVPick", "byg_one", "byg_increase", "byg_lists"),
    "byg_direct": CLAIMS + ("byf_core", "bye_core", "byf_all", "byf_pair"),
}
STATEMENTS = {
    "BYgPack": ("BCeList", "BZkRead"),
    "BYgGain": ("BYgPack", "Within", COUNT, SUM),
    "BYgGrid": ("CountPrime", "CountDvd", "BHwMax", "BGdJump", "BOTotal", SUM, MUL, COUNT),
    "BYgOften": ("BYgGrid", "Within", "BYePoint", "BBHit", COUNT),
    "BYgLate": ("BVOutside", "BORepeat", "BUCoeff", "BYgGrid", "Within", "BYePoint", "BBHit"),
    "BYgOne": ("BYgGain", ROW),
    "BYgPair": ("BZkRead", "BYgGain", ROW),
    "BYgStep": ("BYgOften", "BZkRead", "BYgOne", "BYgPair", ROW),
    "BYgChain": ("BYgStep", SUM, ROW),
    "byg_rank": ("BYgChain", "BUIndependent", "BUMask", "BUCoeff", "BORepeat"),
    "byg_scale": ("BYgStep", "BYgOften", "BYgPair", "BYgLate", "BUCoeff", "BORepeat", SUM),
    "byg_transfer": ("BYgOften", "BORepeat", "BUCoeff", "BUMask"),
    "byg_plain": ("BYgGrid", "BYgGain", "BYgPack", "BUPoint", "BYePoint", "BBHit"),
    "BYgCore": ("BYgPack", "BYgGain", "BYgChain", "BYgStep", "BYgGrid", "BYgOne", "BYgOften", "BYgLate",
                "BYgPair", "BORepeat", "BUCoeff", "BUIndependent", "BZkBox", "BULive"),
    "byg_direct": ("BYgCore",),
    "BYgResult": ("BYfResult", "BYgCore", "BYgDemo"),
    "BYgDemo": ("BYgLate", "BYgOne", "BYgPair", "BUPoint", "BUMask"),
    "byg_return": ("BYgResult",),
    "byg_model": ("BYgResult",),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed doubling tail reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed doubling tail files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byg_core without the byg_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed doubling tail kernel")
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
