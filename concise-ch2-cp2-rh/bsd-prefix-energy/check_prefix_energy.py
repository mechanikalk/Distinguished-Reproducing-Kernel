"""Audit the effect of the signed prefix estimates.

--build [BEnModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prime-multiplicity"))
import check_prime_multiplicity as supplier
from check_prime_multiplicity import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prefix-energy"
PREFIX = "BEn"
ENTRY, MODEL, RESULT = (NS + n for n in ("ben_return", "ben_model", "BEnResult"))
LEDGER_KEY = "prime_multiplicity_summary_sha256"
BSD_LEDGER = "d4111ab86736e8d89822d0e7687ed85a3e65d0d623f21b2623a3a55a8cf459ec"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "ben_corners": ("bcu_double", "bcu_inside", "bcu_pick", "bu_closed", "bv_forget"),
    "ben_two": ("bhq_depth", "bgd_jump", "bo_next", "bk_same"),
    "ben_match": ("ben_two", "bgd_jump", "bu_reading", "count_read_unique"),
    "ben_nodes": ("ben_match", "ben_corners", "bcu_loss_count", "bv_scan", "bu_reading"),
    "ben_chain": ("ben_nodes", "bce_prime", "bu_index", "bcu_count", "bcu_pick"),
    "ben_lower": ("bsg_avoid", "bu_replace", "bu_span", "bu_closed"),
    "ben_exclude": ("bhs_span", "bce_trial", "bcu_inside", "bcu_pick"),
    "ben_compare": ("ben_corners", "ben_lower", "ben_exclude", "ben_transfer",
                    "bin_reach", "bsg_equal", "bsg_separate"),
    "ben_eight": ("bsg_result", "ben_compare", "ben_nodes", "bcu_count"),
    "ben_next": ("ben_product", "ben_shift", "ben_young", "bo_next"),
    "ben_run": ("ben_begin", "ben_next"),
    "ben_read": ("ben_run", "ben_slice", "bmag_size_data"),
    "ben_same": ("ben_square_same", "bcn_mean_equal", "bpz_absolute"),
    "ben_uniform": ("ben_scan_bound", "ben_slice_bound", "ben_subtotal"),
    "ben_unit": ("bsz_flat_mono", "bsx_scan", "bnp_part"),
    "ben_relative": ("ben_run", "ben_unit", "ben_uniform", "ben_same", "ben_cancel", "ben_slice"),
    "ben_adjacent": ("ben_run", "ben_slice", "bpz_prefix", "bpz_early", "ben_square_same"),
    "ben_small": ("ben_run", "ben_slice", "ben_read", "bpz_absolute", "ben_square_same", "bpz_early"),
    "ben_at": ("ben_read", "ben_same", "ben_relative", "ben_adjacent", "ben_small",
               "bcn_forward", "bcn_adjacent", "bpz_joint"),
    "ben_layer": ("ben_at", "bhs_layer", "bsl_layer", "bfs_thin", "bsp_split", "bu_reading"),
    "ben_result": ("brc_result", "ben_two", "ben_chain", "ben_nodes", "ben_compare",
                   "ben_eight", "ben_layer"),
    "ben_return": ("polar_select", "ben_result"),
    "ben_model": ("ben_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BEnMatch": ("BVLeft", "CountRead", "BGdJump", SUM, MUL),
    "ben_nodes": ("BCuCorners", "BVOutside", "BEnMatch", "BOAgree", "BORepeat",
                  "BOTotal", "BUCoeff", ROW),
    "ben_chain": ("BCuCorners", "BUChain", "BEnMatch", "BVOutside", "BOTotal", "BUCoeff"),
    "BEnCompare": ("BUChain", "BUClosed", "BCuList", "BCuCorners", "BVMarked", "BVTally",
                   "BEnMatch", "BVOutside"),
    "ben_compare": ("BEnCompare", "BCuCorners", "BUMask", ROW),
    "ben_eight": ("BEnCompare", "BEnMatch", "BCuCorners", "BUCoeff", "BOTotal"),
    "BEnSquare": ("BOScan", MUL),
    "BEnAt": ("BEnSquare", "BOScan", "BOTotal", "BSmSize", "Box", "Within", SUM, MUL),
    "BEnRead": ("BEnSquare", "BSpSlice", "BOScan", "BSmSize"),
    **{n: ("BEnRead", "BACovers", COUNT, MUL, "Within")
       for n in ("BEnRelative", "BEnAdjacent", "BEnSmall")},
    "ben_relative": ("BHsRelative", "BEnRelative", "BOData"),
    "ben_adjacent": ("BCnAverage", "BEnAdjacent", "BOData"),
    "ben_small": ("BEnSmall", "BPzSmall", "BOData"),
    "BEnAtDepth": ("BEnRead", "BOFades", "BEnSmall", "BEnAdjacent", "BEnRelative"),
    "ben_layer": ("BEnAtDepth", "BSpRough", "BUCoeff", "BORepeat", "BUMask", SUM),
    "BEnResult": ("BRcResult", "BEnAtDepth", "BEnCompare", "BEnMatch", "BCuCorners",
                  "BUChain", "BOAgree", "BORepeat", "BOTotal", "BUCoeff", "BSpRough"),
}
NO_FADE = ("BOThin", "BOFades", "BUBSD")
NO_RANK = ("BUPoint", "BUFree", "BUIndependent", "BUChain", "BUSpan", "BUClosed")
INDEPENDENT = {
    **{n: NO_RANK + NO_FADE for n in ("BEnSquare", "BEnRead", "BEnAt", "BEnRelative",
        "BEnAdjacent", "BEnSmall", "ben_run", "ben_small", "ben_relative", "ben_adjacent",
        "ben_read", "ben_same", "ben_unit", "ben_uniform", "ben_cancel")},
    **{n: NO_RANK for n in ("BEnAtDepth", "ben_at", "ben_layer")},
    **{n: NO_FADE for n in ("ben_corners", "ben_nodes", "ben_chain", "ben_compare",
        "ben_lower", "ben_exclude", "BEnCompare")},
    "BEnMatch": NO_FADE + NO_RANK + ("BCuCorners", "BORepeat", "BUCoeff", "BOAgree"),
    "ben_match": NO_FADE + NO_RANK,
    "ben_two": NO_FADE + NO_RANK,
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed prime_multiplicity reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed prime_multiplicity files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("ben_return", "ben_model")}
DIRECT["ben_return"] = ("polar_select", "ben_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse ben_result without the ben_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed prime_multiplicity kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls brc_result directly. Compare every inherited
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
