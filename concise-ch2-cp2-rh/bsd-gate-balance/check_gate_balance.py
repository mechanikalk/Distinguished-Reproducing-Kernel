"""Audit recovery of bounded point counts at fixed precision.

--build [BGbModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-grid-rate"))
import check_grid_rate as supplier
from check_grid_rate import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-gate-balance"
PREFIX = "BGb"
ENTRY, MODEL, RESULT = (NS + n for n in ("bgb_return", "bgb_model", "BGbResult"))
LEDGER_KEY = "grid_rate_summary_sha256"
BSD_LEDGER = "ca50207fc2cc7cc39485e775b363a0efcfa09bc30be8770b312cdb0f1cabadc6"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bgb_gate": ("bqt_split", "bce_gate", "count_read_unique", "bu_reading"),
    "bgb_list": ("bqt_split", "bce_marks", "bce_zero", "bu_reading"),
    "bgb_collapse": ("bgb_list", "bgb_refit", "bu_count"),
    "bgb_forward": ("bgb_measure", "bgb_triangle"),
    "bgb_lock": ("bgb_gap", "bgb_size"),
    "bgb_observe": ("bge_single", "bge_layer", "bgb_forward"),
    "bgb_local": ("bgb_ceiling", "bgb_dual", "bgb_observe", "bgb_refit"),
    "bgb_prime": ("bcv_saving", "bu_prime"),
    "bgb_estimate": ("bgb_inner", "bgb_size_inner", "bgb_cost", "bfs_totals"),
    "bgb_reverse": ("bgb_prime", "bgb_estimate", "bgb_upper", "bgb_select", "bgb_far", "bgb_down",
                    "bge_single", "bfs_thin", "bmo_loss_div", "bfs_add"),
    "bgb_solo": ("bgb_reverse", "bgb_collapse", "bgb_observe", "bgb_region"),
    "bgb_range": ("bgb_reverse", "bgb_local", "bgb_true", "bgb_gate", "bgb_region"),
    "bgb_tail": ("bgb_range", "bgb_true", "bgb_region"),
    "bgb_first": ("bce_live", "bpo_one"),
    "bgb_rank": ("bgb_range", "bce_many", "bce_common", "bgb_first"),
    "bgb_zero": ("bgb_tail", "bce_first", "bce_common", "bgb_first"),
    "bgb_fit": ("bgb_local", "bgb_true", "bgb_list", "bce_restore", "bpo_member"),
    "bgb_joint": ("bgb_reverse", "bgb_list", "bgb_fit", "bgb_region", "bv_pick", "bv_forget"),
    "bgb_result": ("bge_result", "bgb_eight", "bgb_solo", "bgb_collapse", "bgb_fit", "bgb_joint",
                   "bgb_range", "bgb_tail", "bgb_rank", "bgb_zero"),
    "bgb_return": ("bgb_result", "polar_select"),
    "bgb_model": ("bgb_return", "polar_closed"),
}
RECORD = ("BGbResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
PASS = ("BOFades", "BORepeat", "BUCoeff", "BUMask", "BGbEight", SUM)
STATEMENTS = {
    "BGbEight": (SUM,),
    "BGbCheck": ("BAOnes", "BOTotal", "Box", "Within", SUM, MUL, COUNT, ROW),
    "BGbAt": ("BARead", "BFsInside", "BFsKeep", "BODiv", "BGbCheck", SUM, MUL, POWER),
    "BGbRange": ("BGbAt", "BCeGate", "BCeWide", "CountDvd", "CountPrime", "Smaller", "Within"),
    "BGbTail": ("BGbAt", "BCeGate", "BCeWide", "CountDvd", "CountPrime", "Smaller"),
    "BGbSplit": ("BARead", "BUCount", SUM, COUNT, ROW),
    "bgb_collapse": ("BCeList", "BUPoint", "BGbAt", "BUCount", "BGbCheck", POWER),
    "bgb_estimate": ("BGbCheck", "BGeAdd", "BGeRate", "BOTotal", "Box", MUL),
    "bgb_local": PASS + ("BGbAt", "BGbSplit", ROW),
    "bgb_reverse": PASS + ("BGbAt", "BGbSplit", "Smaller", "Within"),
    "bgb_solo": PASS + ("BUCount", "BFsInside", "BGbCheck", POWER),
    "bgb_range": PASS + ("BGbRange", "BCeTotal", "Within"),
    "bgb_tail": PASS + ("BGbTail", "BCeTotal", ROW),
    "bgb_fit": PASS + ("BGbAt", "BVPick", "BCeTrial"),
    "bgb_joint": PASS + ("BGbAt", "BUIndependent", "BCeTrial", "BCeWide", "Smaller"),
    "bgb_rank": PASS + ("BGbRange", "BUIndependent"),
    "bgb_zero": PASS + ("BGbTail", "BUIndependent"),
    "BGbResult": PASS + ("BGeResult", "BGbCheck", "BGbRange", "BGbTail", "BGbAt", "BUIndependent",
                         "BVPick", "BCeTrial", "BCeTotal", "BCeList", "BUPoint", "BUCount"),
    "bgb_return": RECORD,
    "bgb_model": RECORD,
}
NO_TARGET = ("BUBSD", "BUClaim", "BUStep")
NO_RANK = NO_TARGET + ("BUIndependent", "BUAdvance", "BUFree", "BCeTrial")
NO_CURVE = NO_RANK + ("BUCoeff", "BUMask", "BUHit", "BUError", "BUPoint")
INDEPENDENT = {
    **{n: NO_CURVE for n in ("BGbCheck", "bgb_lock", "bgb_dual", "bgb_gap", "bgb_estimate",
                             "bgb_forward", "bgb_cost", "bgb_down", "bgb_inner", "bgb_upper")},
    **{n: NO_RANK + ("BOFades", "BOThin", "BUCoeff", "BUPoint") for n in (
        "BGbAt", "BGbTail", "BGbRange", "BGbSplit")},
    **{n: NO_RANK for n in ("bgb_list", "bgb_gate", "bgb_solo", "bgb_local", "bgb_prime",
                            "bgb_reverse", "bgb_observe", "bgb_range", "bgb_tail")},
    "bgb_collapse": NO_RANK + ("bgb_reverse", "bgb_observe", "bgb_local"),
    "bgb_fit": NO_TARGET + ("BUIndependent",),
    "bgb_joint": NO_TARGET,
    "bgb_rank": NO_TARGET,
    "bgb_zero": NO_TARGET,
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed grid_rate reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed grid_rate files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bgb_return", "bgb_model")}
DIRECT["bgb_return"] = ("polar_select", "bgb_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bgb_result without the bgb_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed grid_rate kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bge_result directly. Compare every inherited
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
