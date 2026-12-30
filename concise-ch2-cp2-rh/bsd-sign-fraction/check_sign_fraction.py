"""Audit the effect of the signed cancellation estimate.

--build [BFrModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-prime-frequency"))
import check_prime_frequency as supplier
from check_prime_frequency import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-sign-fraction"
PREFIX = "BFr"
ENTRY, MODEL, RESULT = (NS + n for n in ("bfr_return", "bfr_model", "BFrResult"))
LEDGER_KEY = "prime_frequency_summary_sha256"
BSD_LEDGER = "74ee882ba69b33e2f8b7db4a30f8b1b29f11534ac972f8ac5ef7568d275ae7e1"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bfr_floor": ("bor_stride_read", "bo_forward"),
    "bfr_stride": ("bfr_floor",),
    "bfr_filter_step": ("bfr_stride", "bfr_filter_take"),
    "bfr_filter": ("be_trace", "bfr_filter_forward", "bfr_filter_reverse"),
    "bfr_diff": ("bfr_diff_scan", "bfr_diff_half"),
    "bfr_cut": ("bfr_diff", "bfr_trans"),
    "bfr_tail_upgrade": ("bfr_lower",),
    "bfr_filter_tail_reverse": ("bfr_tail_upgrade", "bfr_filter_tail_step",
                                "bfr_filter_scan", "bfr_filter_contract"),
    "bfr_filter_tail": ("be_trace", "bfr_filter_tail_forward", "bfr_filter_tail_reverse"),
    "bfr_diff_tail": ("bfr_late_pair", "bfr_diff_contract", "bfr_tail_upgrade"),
    "bfr_cut_tail": ("bfr_diff_tail", "bfr_tail_trans"),
    "bfr_prime": ("bfr_cut", "bfr_cut_tail", "bfr_filter", "bfr_filter_tail", "be_walk",
                  "bfs_column", "bo_layers"),
    "bfr_stop_cases": ("bfr_band_cases",),
    "bfr_stop": ("bfr_stop_early", "bfr_stop_end", "bfr_stop_cases", "bfr_stop_hit"),
    "bfr_stage": ("bfr_band_cases", "bfr_hit"),
    "bfr_pair": ("bfr_stop", "bfr_stage", "bfr_lower", "bfr_last"),
    "bfr_loss": ("bfr_power", "bfr_prime", "bfr_small", "bfr_pair", "bmd_uniform",
                 "bmd_double", "bng_rough", "bcl_floor", "bcl_ceiling", "bcl_exact"),
    "bfr_fraction": ("bnp_power_pick", "bsp_factor", "bfr_loss", "bng_growth"),
    "bfr_earlier": ("bng_cut", "bul_down", "bfr_fraction", "divisor_within"),
    "bfr_grid": ("bu_reading", "bng_square", "bcl_exact", "bng_cut", "bfr_earlier"),
    "bfr_result": ("bpf_result", "bfr_fraction", "bfr_earlier", "bfr_grid"),
    "bfr_return": ("polar_select", "bfr_result", NS.removesuffix("RH.") + "hs_member_rule"),
    "bfr_model": ("bfr_return", "polar_closed", "polar_recover"),
}
LAYER = ("BUMask", "BORepeat", "BUCoeff", "BClOften", COUNT, ROW)
STATEMENTS = {
    "BFrCap": ("BSmSize", "BOScan", "Within", COUNT, MUL),
    "BFrBand": ("BSmSize", "BOScan", "Within", COUNT, MUL),
    "BFrControl": ("BFrCap", COUNT, ROW, MUL),
    "BFrTail": ("BFrBand", COUNT, ROW, MUL),
    "BFrStop": ("BSmSize", "BOScan", "Within", COUNT, ROW, MUL),
    "bfr_prime": ("BFrControl", "BFrTail", "BSpCut", "BUCoeff", "BORepeat", "CountPrime"),
    "bfr_pair": ("BFrControl", "BFrTail", "BFrStop", "BCrSmall", "BSmSize", "BMdPeaks"),
    "bfr_loss": LAYER + ("Smaller", "CountPrime", "CountDvd"),
    "bfr_fraction": LAYER + ("Smaller",),
    "bfr_earlier": LAYER + ("BClLoss", "Within"),
    "bfr_grid": LAYER + ("BClLoss", "BUCount", "CountPrime", "CountDvd", "Within",
                          "Smaller", SUM, MUL),
    "BFrResult": LAYER + ("BPfResult", "BClLoss", "BUCount", "CountPrime", "CountDvd",
                           "Within", "Smaller", SUM, MUL),
}
NO_RANK = supplier.NO_RANK + ("BOFades", "BUBSD", "BPfFew", "BPySteps")
INDEPENDENT = {
    **{name: NO_RANK + ("BOThin",) for name in
       ("BFrControl", "BFrTail", "BFrStop", "bfr_prime", "bfr_pair", "bfr_small")},
    **{name: NO_RANK for name in ("bfr_loss", "bfr_fraction", "bfr_earlier", "bfr_grid")},
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed prime_frequency reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed prime_frequency files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bfr_return", "bfr_model")}
DIRECT["bfr_return"] = ("polar_select", "bfr_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bfr_result without the bfr_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed prime_frequency kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bpf_result directly. Compare every inherited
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
