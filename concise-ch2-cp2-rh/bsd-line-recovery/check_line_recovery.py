"""Audit equation recovery from abscissa triples.

--build [BDrModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-line-positions"))
import check_line_positions as supplier
from check_line_positions import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-line-recovery"
PREFIX = "BDr"
ENTRY, MODEL, RESULT = (NS + n for n in ("bdr_return", "bdr_model", "BDrResult"))
CORE_ENTRY = NS + "bdr_direct"
LEDGER_KEY = "line_positions_summary_sha256"
BSD_LEDGER = "d9d18909cd1f01527f3a3a37b7ca842f67b2b11297842f5963d15348af440548"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bdr_root": ("bcu_quot", "bcu_quot_gap", "bp_sum"),
    "bdr_third": ("bdr_root", "bcu_quot_step"),
    "bdr_drop": ("bdr_distinct", "bdr_third", "bu_nested"),
    "bdr_secants": ("bcu_reverse", "bcu_secant", "bcu_lines", "bp_line_gap"),
    "bdr_gap": ("bp_line_gap", "zr_sub"),
    "bdr_double": ("bp_grid", "bp_swap"),
    "bdr_signs": ("bdr_sign", "bs_neg_sq"),
    "bdr_squares": ("bdr_signs", "bdr_gap", "bdr_double", "ho_cancel"),
    "bdr_pair": ("bdr_squares", "bdr_remove", "bdr_reduce"),
    "bdr_linear": ("ho_cancel", "bp_sum"),
    "bdr_four": ("bdr_pair", "bdr_linear"),
    "bdr_rigid": ("bdr_four",),
    "bdr_out": ("bpo_back",),
    "bdr_free": ("bdr_drop", "bu_replace", "bdr_secants", "bdr_out", "bu_nested"),
    "bdr_chain": ("bdr_free", "bu_more", "bu_nested"),
    "bdr_second": ("bo_second", "bo_layer"),
    "bdr_total": ("biv_copy",),
    "bdr_read": ("bdr_rigid", "bo_whole", "bu_mask", "bgd_coeff", "bdr_second",
                 "bu_reading", "bo_layers", "bdr_total", "bgd_spans", "bo_replace"),
    "bdr_inside": ("bdr_read",),
    "bdr_result": ("bdr_rigid", "bdr_free", "bdr_chain", "bdr_read", "bdr_inside"),
    "bdr_direct": ("polar_select", "bdr_result"),
    "bdr_return": ("bdr_direct", "blo_result", "polar_select", "bdr_chain", "bdr_read"),
    "bdr_model": ("bdr_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "bdr_drop": ("BUPoint", "BUFree", "BUClosed", "BUSpan", ROW),
    "bdr_secants": ("BUPoint", "BULine", ROW),
    "bdr_double": (MUL, SUM),
    "bdr_squares": ("BUPoint", "BULine", ROW, SUM, MUL),
    "bdr_pair": ("BULine", ROW, SUM, MUL),
    "bdr_four": ("BULine", ROW),
    "BDrLines": ("BULine", ROW),
    "BDrBetween": ("BDrLines",),
    "bdr_rigid": ("BDrLines", ROW),
    "bdr_free": ("BUFree", "BUSpan", "BULive", "BUClosed", "BDrBetween"),
    "bdr_chain": ("BUChain", "BUClosed", "BDrBetween", ROW),
    "bdr_second": ("BOData", "BOTotal", "BORepeat", SUM, ROW),
    "BDrRead": ("BUCoeff", "BORepeat", "BOTotal", "BOAgree", "BUChain", "BUIndependent",
                "BOFades", SUM, ROW),
    "bdr_read": ("BDrLines", "BDrRead", "BUMask"),
    "bdr_inside": ("BDrBetween", "BULine", "BDrRead", "BUMask"),
    "BDrCore": ("BDrLines", "BDrBetween", "BDrRead", "BUChain", "BUFree",
                  "BULine", "BULive", "BUClosed", "BUSpan", "BUMask"),
    "BDrResult": ("BLoResult", "BDrCore"),
    "bdr_total": ("BOData", "BOAgree", "BOTotal"),
    "bdr_direct": ("BDrCore",),
    "bdr_return": ("BDrResult",),
    "bdr_model": ("BDrResult",),
}
NO_RANK = ("BUIndependent", "BUChain", "BUFree", "BUSpan", "BUClosed", "BUBSD")
NO_TOTAL = ("BORepeat", "BOTotal", "BUCoeff", "BOFades", "BOThin", "BUMask", "BUCount",
            "BPoAt", "BPoClear", "BPoWitness", "BDrRead", "BUBSD")
INDEPENDENT = {
    **{n: NO_TOTAL + NO_RANK[:-1] for n in
       ("BDrLines", "BDrBetween", "bdr_four", "bdr_rigid", "bdr_pair", "bdr_squares",
        "bdr_secants", "bdr_root", "bdr_third")},
    "bdr_drop": NO_TOTAL + ("BUChain", "BUIndependent", "bdr_secants"),
    "bdr_free": NO_TOTAL + ("BUChain", "BUIndependent", "bdr_rigid"),
    "bdr_chain": NO_TOTAL + ("BUIndependent", "bdr_rigid"),
    "bdr_second": NO_RANK + ("BOThin", "BOFades", "BUPoint", "BUCoeff", "BUMask"),
    "bdr_total": NO_RANK + ("BSpSlice", "BPoAt", "BUCoeff", "BOThin", "BOFades"),
    "bdr_direct": ("BLoResult", "blo_result", "BUBSD", "BPoAt", "BSpSlice", "BSgBuild",
                   "biv_exact", "BDrResult"),
    "bdr_read": ("bdr_chain", "bdr_free", "bdr_drop", "BUBSD"),
    "bdr_inside": ("bdr_chain", "bdr_free", "bdr_drop", "BUBSD"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed line_positions reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed line_positions files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bdr_return", "bdr_model")}
DIRECT["bdr_return"] = ("bdr_direct", "blo_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bdr_result without the bdr_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed line_positions kernel")
    rows, proofs, *_ = json.loads(raw)
    # The aggregate calls blo_result directly. Compare every inherited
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
