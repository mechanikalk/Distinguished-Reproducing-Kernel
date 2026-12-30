"""Audit the two scan outputs on common square endpoints.

--build [BSqModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-gate-balance"))
import check_gate_balance as supplier
from check_gate_balance import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-square-return"
PREFIX = "BSq"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsq_return", "bsq_model", "BSqResult"))
LEDGER_KEY = "gate_balance_summary_sha256"
BSD_LEDGER = "0a03bfd2aeeefd4c28e8d1a2d13f7107ec77c0f6a76349ec4f92fb1d95fc6473"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bsq_position": ("bsq_delete", "bce_same", "ba_single", "bv_cell_same"),
    "bsq_delete": ("bce_seen", "bce_hit", "ba_take", "bv_cut"),
    "bsq_dual": ("bgb_lock", "bgb_triangle"),
    "bsq_points": ("bsq_dual", "bgb_list", "bsq_sum", "bgb_ceiling"),
    "bsq_face": ("bsq_points", "bsq_position", "bsq_base"),
    "bsq_omit": ("bpo_positive", "bv_power", "bfs_add", "bmo_loss_div"),
    "bsq_twice": ("bsq_bend", "bsq_extent", "bk_next"),
    "bsq_cutoff": ("bsq_twice", "bsq_omit", "bsq_bracket"),
    "bsq_late": ("bsq_cutoff", "bgb_region", "bce_after"),
    "bsq_windows": ("bwn_runs", "bwn_chord", "bwn_flat", "bwn_same", "bcv_first", "bex_descend"),
    "bsq_residual": ("bge_measure", "bfs_totals", "bgb_triangle"),
    "bsq_earlier": ("bsq_windows", "bsq_residual", "bge_single"),
    "bsq_recur": ("bsq_earlier", "bsq_face"),
    "bsq_estimate": ("bgb_cost", "bgb_size_inner", "bfs_totals"),
    "bsq_reverse": ("bwn_square", "bwn_chord", "bwn_shift", "bgb_select", "bgb_prime", "bgb_far",
                    "bgb_inner", "bge_single", "bsq_estimate", "bsq_down", "bsq_sum"),
    "bsq_exact": ("bsq_face", "bgb_observe", "bsq_reverse", "bgb_list", "bce_cover"),
    "bsq_rank": ("bsq_earlier", "bsq_points", "bce_restore", "bv_forget"),
    "bsq_joint": ("bsq_rank", "bsq_reverse", "bgb_fit", "bgb_list", "bce_trial", "bv_pick"),
    "bsq_result": ("bgb_result", "bsq_recur", "bsq_cutoff", "bsq_late", "bsq_rank", "bsq_joint", "bsq_exact"),
    "bsq_return": ("bsq_result", "polar_select"),
    "bsq_model": ("bsq_return", "polar_closed"),
}
RECORD = ("BSqResult", NS.removesuffix("RH.") + "rax_solution", NS.removesuffix("RH.") + "hs_member")
ROW_TEST = ("BORepeat", "BUCoeff", "BUMask", "BGbEight", SUM)
STATEMENTS = {
    "BSqCheck": ("BAOnes", "BOTotal", "Box", SUM, MUL),
    "BSqAt": ("BARead", "BFsInside", "BFsKeep", "BODiv", "BSqCheck", SUM, MUL),
    "BSqFace": ("BARead", "BCeIn", "BCeList", "BCeWide", "BCuFresh", "BSqAt", "BUPoint", "BVInsert", ROW),
    "BSqTrials": ("BCeIn", "BCeTrial", "BCeWide", "BSqAt", "Within", SUM, MUL, POWER),
    "bsq_cutoff": ROW_TEST + ("BSqCheck", "Within", POWER, MUL),
    "bsq_late": ROW_TEST + ("BSqCheck", "Smaller", POWER),
    "bsq_points": ROW_TEST + ("BSqCheck", "BSqAt", "BUPoint", "BARead", "BCeList", "BUCount"),
    "bsq_position": ("BARead", "BCeIn", "BCeList", "BCeWide", "BCuFresh", "BUPoint", "BVInsert", ROW),
    "bsq_recur": ROW_TEST + ("BOFades", "BSqFace", "Within", POWER, MUL),
    "bsq_exact": ROW_TEST + ("BOFades", "BSqFace", "Within", POWER, MUL),
    "bsq_reverse": ROW_TEST + ("BOFades", "BGbSplit", "BSqAt", "Within", "Smaller", MUL),
    "bsq_rank": ROW_TEST + ("BOFades", "Within", "BSqTrials", "BUIndependent"),
    "bsq_joint": ROW_TEST + ("BOFades", "Smaller", "BSqTrials", "BUIndependent"),
    "BSqResult": ROW_TEST + ("BGbResult", "BSqCheck", "BSqFace", "BSqTrials", "BOFades", "BUIndependent"),
    "bsq_return": RECORD,
    "bsq_model": RECORD,
}
NO_TARGET = ("BUBSD", "BUClaim", "BUStep")
NO_RANK = NO_TARGET + ("BUIndependent", "BUAdvance", "BUFree", "BCeTrial")
NO_CURVE = NO_RANK + ("BUCoeff", "BUMask", "BUHit", "BUError", "BUPoint")
INDEPENDENT = {
    **{n: NO_CURVE for n in ("BSqCheck", "BSqError", "bsq_twice", "bsq_dual", "bsq_estimate",
                             "bsq_down", "bsq_residual", "bsq_bracket")},
    "BSqAt": NO_RANK + ("BOFades", "BOThin", "BUCoeff", "BUPoint", "BUCount"),
    "BSqTrials": NO_TARGET + ("BOFades", "BOThin", "BUIndependent", "BVPick"),
    "BSqFace": NO_RANK + ("BOFades", "BOThin", "BUCoeff"),
    "bsq_position": NO_RANK + ("BOFades", "BOThin", "BUCoeff"),
    **{n: NO_RANK for n in ("bsq_cutoff", "bsq_late", "bsq_omit", "bsq_points", "bsq_face", "bsq_earlier",
                            "bsq_recur", "bsq_reverse", "bsq_exact")},
    "bsq_rank": NO_TARGET + ("bsq_reverse", "bgb_rank"),
    "bsq_joint": NO_TARGET + ("bgb_joint",),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed gate_balance reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed gate_balance files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bsq_return", "bsq_model")}
DIRECT["bsq_return"] = ("polar_select", "bsq_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bsq_result without the bsq_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed gate_balance kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bgb_result directly. Compare every inherited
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
