"""Audit the effect of prime frequency bounds.

--build [BPfModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prefix-energy"))
import check_prefix_energy as supplier
from check_prefix_energy import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prime-frequency"
PREFIX = "BPf"
ENTRY, MODEL, RESULT = (NS + n for n in ("bpf_return", "bpf_model", "BPfResult"))
LEDGER_KEY = "prefix_energy_summary_sha256"
BSD_LEDGER = "7c4bdba0c6d28f37a3101f5bfbc4a5775ca77284445635308319c25a1c34a7df"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bpf_only": ("bpf_pad", "bpf_scan", "bpg_unit"),
    "bpf_hit": ("bpf_only", "count_euclid"),
    "bpf_block": ("bpf_only", "bx_block_info", "multiplicity_support"),
    "bpf_save_total": ("bpf_block", "bpf_save_prime", "bcv_lift_product", "bx_block_exists"),
    "bpf_saving": ("bcv_linear", "bwn_shift_saving", "bsp_factor", "bpf_save_total"),
    "bpf_restore": ("bhw_block_cap", "bpg_split", "bpg_div_add"),
    "bpf_mask": ("bpf_restore", "bpf_linear"),
    "bpf_floor_extend": ("bk_swap", "ba_fold_column", "bpf_floor_row"),
    "bpf_floor_copies": ("bpf_floor_extend", "bpf_floor_scale", "bpf_turn"),
    "bpf_floor": ("bpf_floor_copies", "be_mono"),
    "bpf_square": ("bpf_cells", "bk_swap", "ba_fold_column", "bmd_slice_scan"),
    "bpf_multiples": ("bor_stride_read", "bb_pass_data", "bk_stride"),
    "bpf_line": ("bpf_allow", "bpf_hit"),
    "bpf_column": ("bpf_multiples", "bpf_line", "bpf_floor", "residue_unique"),
    "bpf_moment": ("bpf_turn", "bpf_square", "bpf_column", "bpf_allow"),
    "bpf_young": ("bpf_twice", "be_mono"),
    "bpf_cancel": ("be_skip", "be_order", "bp_grid"),
    "bpf_average": ("bpf_moment", "bpf_young", "bpf_collect", "bpf_cancel"),
    "bpf_prefix": ("bpf_saving", "bpf_mask", "bpf_average", "bu_mask"),
    "bpf_budget": ("bpf_first", "bsz_scan_le", "bcl_ceiling", "bsz_flat_mono"),
    "bpf_convert": ("bpf_budget", "bsm_size", "bq_box_mul"),
    "bpf_rate": ("bpf_prefix", "bpf_convert", "bpf_abs", "bmd_uniform"),
    "bpf_few": ("bpf_average", "bpf_pos", "bpf_restore"),
    "bpf_flat": ("bpg_prefix", "bpf_few", "be_order"),
    "bpf_thin": ("bpf_extend", "bpf_pos", "be_plus"),
    "bpf_dense": ("bpy_dense", "bpf_save_prime", "bsx_scan"),
    "bpf_depth": ("ben_nodes", "bpf_dense", "bpf_flat", "bpf_thin"),
    "bpf_chain": ("bcu_count", "bcu_pick", "bpf_depth", "bu_index", "bv_forget", "bv_pick"),
    "bpf_independent": ("bpf_chain",),
    "bpf_result": ("ben_result", "bpf_rate", "bpf_depth", "bpf_independent"),
    "bpf_return": ("polar_select", "bpf_result"),
    "bpf_model": ("bpf_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BPfTerm": ("BPgPrime", "CountDivision", ROW),
    "BPfTimes": (MUL,),
    "BPfCell": ("BLTerm", "BODiv", "BPfTimes", "BPgUnit"),
    "bpf_hit": ("BPgUnit", "CountPrime", "CountDvd", "BODiv", SUM, ROW),
    "bpf_block": ("BXBlock", "BODiv", "BPgUnit", "CountDvd", SUM, ROW),
    "bpf_moment": ("BPfTimes", "BODiv", "BOScan", "BPgUnit", "Within", SUM, MUL),
    "bpf_prefix": ("BUMask", "BORepeat", "BUCoeff", "BSmSize", "BOScan", "BODiv",
                   "BPgUnit", "Within", COUNT, MUL),
    "BPfRate": ("BSmSize", "BOScan", "BOTotal", "BODiv", "BPgUnit", "Within", "Box", MUL),
    "bpf_rate": ("BORepeat", "BUCoeff", "BPfRate", "BSmSize", "BOThin", "BUMask"),
    "BPfFew": ("BODiv", "BPgPrime", "BPgUnit", "CountDvd", "Within", COUNT, ROW),
    "bpf_few": ("BPfFew", "CountPrime", "CountDvd", "BPgUnit", "BOScan", "Within", MUL),
    "bpf_flat": ("BVOutside", "BPfFew", "BSzFlat"),
    "bpf_thin": ("BPfFew", "BSzFlat", "BOThin"),
    "bpf_dense": ("BPfFew", "BVOutside", "BOThin"),
    **{name: ("BEnMatch", "BCuCorners", "BPfFew", "BOTotal", "BOThin", "BORepeat",
              "BUCoeff", "BUMask", "CountPrime", extra)
       for name, extra in (("bpf_depth", ROW), ("bpf_chain", "BUChain"),
                           ("bpf_independent", "BUIndependent"))},
    "BPfResult": ("BEnResult", "BPfRate", "BPfFew", "BEnMatch", "BOTotal", "BCuCorners",
                  "BOThin", "BORepeat", "BSmSize", "BUCoeff", "BUIndependent", "BUMask"),
}
NO_FADE = ("BOThin", "BOFades", "BUBSD")
NO_RANK = ("BUPoint", "BUFree", "BUIndependent", "BUChain", "BUSpan", "BUClosed")
INDEPENDENT = {
    **{n: NO_RANK + NO_FADE for n in ("BPfTerm", "BPfTimes", "BPfCell", "BPfRate", "BPfFew",
        "bpf_block", "bpf_hit", "bpf_moment", "bpf_average", "bpf_few", "bpf_flat",
        "bpf_saving", "bpf_prefix", "bpf_budget", "bpf_convert")},
    **{n: NO_RANK + ("BOFades", "BUBSD") for n in ("bpf_dense", "bpf_thin", "bpf_rate")},
    **{n: ("BOFades", "BUBSD", "bpf_rate", "bpf_prefix") for n in
        ("bpf_depth", "bpf_chain", "bpf_independent")},
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed prefix_energy reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed prefix_energy files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bpf_return", "bpf_model")}
DIRECT["bpf_return"] = ("polar_select", "bpf_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bpf_result without the bpf_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed prefix_energy kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls ben_result directly. Compare every inherited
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
