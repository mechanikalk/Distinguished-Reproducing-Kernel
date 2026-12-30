"""Check the absolute mass along the whole tail.

--build [BYqModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-grid-response"))
import check_grid_response as supplier
from check_grid_response import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-square-mass"
PREFIX = "BYq"
ENTRY, MODEL, RESULT = (NS + n for n in ("byq_return", "byq_model", "BYqResult"))
CORE_ENTRY = NS + "byq_direct"
LEDGER_KEY = "grid_response_summary_sha256"
BSD_LEDGER = "fb6dac4a0c15abb6f8d7dfb7c7506ed0638727351ea295f10a1593c38e34c4e4"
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
    "byq_cost": ("byp_det", "be_column_pair", "byq_cost_sq"),
    "byq_hyper": ("be_column_pair", "byq_hyper_step"),
    "byq_local": ("byq_expand", "byq_hyper", "byq_cost"),
    "byq_image_step": ("byq_image_square", "byq_image_fresh", "crt_product_dvd"),
    "byq_base": ("byq_base_single", "bgr_scale"),
    "byq_stride": ("byq_image_step", "bmd_slice_size", "bds_stride", "bmd_slice_scan"),
    "byq_join": ("byq_local", "byq_add", "byq_separate", "byq_stride", "bwy_scan"),
    "byq_blocks": ("byp_band", "byq_base", "byq_join", "bu_data"),
    "byq_extend": ("byq_tail_scale", "bsz_flat_mono", "bmo_order"),
    "byq_pack": ("byq_image_unique", "byq_image_fresh", "byq_add", "byq_le"),
    "byq_all": ("byq_blocks", "byq_extend", "byq_pack", "byq_tail"),
    "byq_tail": ("byq_tail_scale", "bmd_double"),
    "byq_slope": ("bng_rough",),
    "byq_loss": ("byq_slope", "bng_rate", "bmd_extract_cut"),
    "byq_core": ("byq_all", "byq_loss", "bcl_axis", "bcl_blank", "bng_square"),
    "byq_direct": ("byq_core", "polar_select", MEMBER),
    "byq_pay": ("bmd_pay", "be_order"),
    "byq_joint": ("byq_pay", "bsp_layer", "bo_replace"),
    "byq_return": ("byq_direct", "byq_joint", "byp_core", "byp_joint", "byp_empty", MEMBER),
}
ROUTES = {
    "byq_direct": ("polar_select", "bu_mask", "bu_law", "byp_det", "byq_cross",
                   "byq_image_step", "byq_image_unique", "byq_blocks", "byq_loss"),
    "byq_return": ("byq_direct", "byq_pay", "byp_empty", "bu_step"),
    "byq_model": ("byq_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYqImage": ("CountDvd", POWER, MUL, COUNT),
    "BYqPart": ("BOData", "BSmSize", COUNT, ROW),
    "BYqMass": ("BYqPart", "BYqImage", "BOScan", MUL, "Within"),
    "byq_blocks": ("BUCoeff", "BYqMass", "BSpAvoid", "CountPrime", MUL),
    "BYqTail": ("BSmSize", "BOScan", "BOTotal", "Within", ROW, COUNT, MUL),
    "BYqBoth": ("BClLoss", "Within", COUNT, MUL),
    "BYqCore": ("BUMask", "BUCoeff", "BYqTail", "BSpRough", "BYqBoth", "Smaller"),
    "BYqPay": ("BClLoss", MUL, COUNT, "Within"),
    "BYqJoint": ("BUCoeff", "BYqPay", "BOFades", "BSpRough"),
    "BYqResult": ("BYpResult", "BYqCore", "BYqJoint"),
    "byq_direct": ("BYqCore",),
    "byq_return": ("BYqResult",),
    "byq_model": ("BYqResult",),
}
INDEPENDENT = {
    "byq_direct": ("BUIndependent", "BUFree", "BUAdvance", "BOFades", "BOThin", "BUBSD", "byq_joint"),
    "byq_all": ("BClLoss", "BOFades", "BOThin", "byq_pay", "byq_loss"),
    "byq_image_unique": ("BUCoeff", "BOScan", "BClLoss", "BOThin"),
    "byq_joint": ("BUIndependent", "BUFree", "BUBSD", "byq_return"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed grid response reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed grid response files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byq_core without the byq_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed grid response kernel")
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
