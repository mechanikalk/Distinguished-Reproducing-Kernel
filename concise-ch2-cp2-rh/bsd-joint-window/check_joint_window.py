"""Check simultaneous size bounds on the same signed totals.

--build [BYhModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-grid-gains"))
import check_grid_gains as supplier
from check_grid_gains import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-joint-window"
PREFIX = "BYh"
ENTRY, MODEL, RESULT = (NS + n for n in ("byh_return", "byh_model", "BYhResult"))
CORE_ENTRY = NS + "byh_direct"
LEDGER_KEY = "grid_gains_summary_sha256"
BSD_LEDGER = "b0f29c7f23522457bc429a6ede2ab69f76f535e6b3b059adc972ac52af7af22f"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


DIRECT = {
    "byh_step": ("bsp_compare", "byb_sign_count", "be_neg"),
    "byh_sign": ("byh_step", "bcv_first", "byb_sign_jump", "byb_sign_start"),
    "byh_pulse": ("byh_sign", "bmd_family", "bcl_witness", "bmd_double", "byb_mono"),
    "byh_shift": ("byf_lower", "bp_square_gap", "bk_next"),
    "byh_add": ("byh_shift", "byh_fit", "byf_square"),
    "byh_accum": ("byh_add",),
    "byh_early": ("bds_finite",),
    "byh_push": ("byh_accum", "byh_early", "byf_tail", "bk_transfer"),
    "byh_later": ("bsp_join", "byf_push", "byf_run", "bo_layers"),
    "byh_all": ("byh_later", "byh_push", "byh_pulse"),
    "byh_unit": ("bds_bound", "read_no_back"),
    "byh_orient": ("byh_all", "byh_unit"),
    "byh_window": ("byh_window_bound", "byb_sign_jump", "bcv_first", "byb_mono"),
    "byh_window_bound": ("be_drop", "be_plus", "bk_next"),
    "byh_sides": ("byh_orient", "byf_stop", "byh_window"),
    "byh_sample": ("byh_sides",),
    "byh_down": ("byf_small", "byh_window", "byh_sample", "byh_bound"),
    "byh_together": ("byh_down", "bo_replace"),
    "byh_core": ("byh_orient", "byh_sides", "byh_sample", "byh_first"),
    "byh_direct": ("polar_select", "byh_core", MEMBER),
    "byh_return": ("byh_direct", "byh_down", "byh_together", "byg_core", "byg_demo", MEMBER),
}
ROUTES = {
    "byh_direct": ("byh_shift", "byh_accum", "byh_push", "byh_later", "byh_orient",
                   "byh_window", "bcl_witness", "bmd_double", "bcv_first", "byb_sign_jump",
                   "bk_transfer", "byf_tail", "byf_lower", "bsm_size", "BYhHit",
                   "BYhSample", "BYhWindow", "BYfRise", "BORepeat", "BUCoeff"),
    "byh_return": ("BYgResult", "byg_rank", "byg_plain", "byf_pair", "byh_together",
                   "BUClaim", "BUBSD", "BUIndependent", "BOFades"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BZkStep", "BYgChain", "BVPick")
INDEPENDENT = {
    **{n: CLAIMS + RANK + ("BYbSmall", "BYfPair", "BVLeft", "BVMarked", "BYgGrid")
       for n in ("BYhHit", "BYhPulse", "BYhSample", "BYhWindow", "BYhTogether", "BYhCore")},
    **{n: CLAIMS + RANK + ("byf_all", "byf_small", "byb_sign", "byc_alternative", "bmd_uniform")
       for n in ("byh_sign", "byh_orient", "byh_sides", "byh_sample", "byh_direct")},
    "byh_push": CLAIMS + RANK + ("byh_pulse", "byf_start", "BYhHit"),
    "byh_together": RANK + ("BUClaim", "BUBSD", "BUStep"),
}
STATEMENTS = {
    "BYhHit": ("BOTotal", "BSmSize", "Box", MUL, COUNT, "Within"),
    "BYhWindow": ("BOTotal", "BSmSize", "Box", MUL, COUNT, SUM, "Within"),
    "BYhTogether": ("BOTotal", "BSmSize", "Box", MUL, COUNT, SUM, "Within"),
    "BYhSample": ("BOTotal", MUL, COUNT, "Within", "Box"),
    "BYhPulse": ("BOTotal", MUL, COUNT, SUM, "Within"),
    "byh_sign": ("BORepeat", "BUCoeff", "BOTotal", "BSmSize", "BYhHit"),
    "byh_accum": ("BYhPulse", "BOScan", "BKAt", MUL, "Within"),
    "byh_push": ("BYhPulse", "BODiv", "BYfRise"),
    "byh_orient": ("BORepeat", "BUCoeff", "Smaller", ROW, SUM, "BYfRise", "BYhHit"),
    "byh_sides": ("BORepeat", "BUCoeff", "BOTotal", "Smaller", ROW, SUM, "BYhWindow"),
    "byh_sample": ("BORepeat", "BUCoeff", "Smaller", "BYhSample", "BYhWindow"),
    "byh_down": ("BORepeat", "BUCoeff", "BOFades", "Within", "BYhWindow"),
    "byh_together": ("BORepeat", "BUCoeff", "BOFades", "Within", "BYhTogether"),
    "BYhCore": ("BORepeat", "BUCoeff", "BYfRise", "BYhHit", "BYhWindow", "BYhSample"),
    "byh_direct": ("BYhCore",),
    "BYhResult": ("BYgResult", "BYhCore", "BYhWindow", "BYhTogether", "BOFades"),
    "byh_return": ("BYhResult",),
    "byh_model": ("BYhResult",),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed grid gains reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed grid gains files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byh_core without the byh_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed grid gains kernel")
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
