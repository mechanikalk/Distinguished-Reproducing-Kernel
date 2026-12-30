"""Audit the signed prefix estimates.

--build [BPzModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-span-growth"))
import check_span_growth as supplier
from check_span_growth import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prefix-descent"
PREFIX = "BPz"
ENTRY, MODEL, RESULT = (NS + n for n in ("bpz_return", "bpz_model", "BPzResult"))
LEDGER_KEY = "span_growth_summary_sha256"
BSD_LEDGER = "8a330bc34cf561bb5ce737bf97b01a5367188b6e2ba6a5b876db5edeafbe7580"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bpz_unique": ("bcn_mean_equal",),
    "bpz_total": ("bo_prefix", "bcn_mean_equal"),
    "bpz_prefix": ("be_plus", "bo_next"),
    "bpz_gap": ("bsp_slope", "bk_single", "bsp_past"),
    "bpz_quarter": ("residue_exists", "bwn_budget_floor", "bpg_cancel"),
    "bpz_mass": ("bpz_gap", "bq_box_mul", "be_plus", "bo_next", "bsp_compare"),
    "bpz_size_same": ("bcn_mean_equal",),
    "bpz_absolute": ("bpz_size_same", "bo_prefix"),
    "bpz_gap_same": ("bk_at_data",),
    "bpz_weight": ("bpz_gap_same", "bpz_size_same", "bo_prefix"),
    "bpz_before": ("bpz_prefix", "bcn_backward"),
    "bpz_early": ("bsp_prefix_bound", "bsm_charge"),
    "bpz_scale": ("be_order", "be_mono"),
    "bpz_read": ("bsp_abel", "bpz_mass"),
    "bpz_fixed": ("bcn_average_read", "bpz_prefix", "bpz_read", "bpz_unique", "bpz_total",
                  "bpz_absolute", "bpz_weight"),
    "bpz_upper": ("bpz_read", "bpz_weight", "be_mono"),
    "bpz_after": ("bpz_read", "count_common_multiple", "be_drop"),
    "bpz_run": ("bpz_early", "bpz_mass", "bpz_quarter", "bsp_abel", "bpz_absolute",
                "bpz_scale", "row_count_descent"),
    "bpz_lower": ("bpz_run", "be_order"),
    "bpz_loss": ("within_trans",),
    "bpz_recover": ("bpz_read", "bpz_weight", "be_order"),
    "bpz_joint": ("bpz_loss", "bpz_recover", "bpz_upper", "bpz_after", "bpz_lower", "bpz_before"),
    "bpz_at": ("bpz_joint", "bpz_fixed"),
    "bpz_slice": ("bpz_at", "bfs_thin", "bo_more"),
    "bpz_mark": ("bpz_slice",),
    "bpz_result": ("bsr_result", "bo_layer", "bfs_thin", "bpz_at", "bpz_slice", "bsl_active",
                   "bv_forget", "bu_advance", "bcn_marks", "bpz_mark"),
    "bpz_return": ("polar_select", "bpz_result"),
    "bpz_model": ("bpz_return", "polar_closed"),
}
RECORD = ("BPzResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
PREFIX_SIZE = ("BOScan", "BSpSlice", "BSmSize")
WEIGHT = ("BPzWeight", "BACovers", COUNT, MUL, "Within")
STATEMENTS = {
    "BPzWeight": PREFIX_SIZE + ("BSpGap", MUL),
    "BPzFixed": PREFIX_SIZE + WEIGHT + ("BOTotal", "BODiv", "Box", ROW),
    "BPzSmall": PREFIX_SIZE + ("BACovers", MUL, "Within"),
    "BPzBound": WEIGHT,
    "BPzLoss": WEIGHT + ("BOTotal", "BODiv", "Box", SUM),
    "BPzAt": ("BPzFixed", "BPzSmall", "BPzLoss", "BPzBound", "BOFades"),
    "BPzMark": ("BCnMark", "BSlFork", "BSlSlice", "BSlSeparate", "BUCoeff", "BPzAt", MUL),
    "bpz_mass": PREFIX_SIZE + ("BSpMix", "BPzWeight", "Box", "Within", MUL, SUM),
    "bpz_joint": ("BOData", "BPzSmall", "BOThin", "BODiv", "BPzLoss", "BPzBound"),
    "bpz_slice": ("BSlActive", "BSlSlice", "BPzAt", SUM),
    "BPzResult": ("BSrResult", "BUMask", "BUCoeff", "BORepeat", "BPzAt", "BVPick",
                  "BVOutside", "BPzMark", "BSlSlice", SUM),
    "bpz_return": RECORD, "bpz_model": RECORD,
}
NO_TARGET = ("BUBSD", "BUClaim", "BUStep")
NO_RANK = NO_TARGET + ("BUIndependent", "BUAdvance", "BUFree", "BUChain", "BVPick")
NO_SIGN_TEST = NO_RANK + ("BOFades", "BOThin", "BUCoeff", "BORepeat", "BGeRead", "BSpSmall")
INDEPENDENT = {
    **{n: NO_SIGN_TEST for n in ("BPzWeight", "BPzFixed", "BPzSmall", "BPzBound", "BPzLoss",
                                 "bpz_gap", "bpz_quarter", "bpz_mass", "bpz_fixed",
                                 "bpz_upper", "bpz_run", "bpz_lower", "bpz_loss")},
    **{n: NO_RANK + ("BOFades", "BUCoeff", "BSpSmall") for n in
       ("bpz_before", "bpz_after", "bpz_recover", "bpz_joint")},
    "bpz_at": NO_RANK + ("BUCoeff",),
    "bpz_slice": NO_RANK,
    "bpz_mark": NO_TARGET + ("BUIndependent", "BVPick"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed span_growth reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed span_growth files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bpz_return", "bpz_model")}
DIRECT["bpz_return"] = ("polar_select", "bpz_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bpz_result without the bpz_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed span_growth kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bsr_result directly. Compare every inherited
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
