"""Audit the central depth comparisons using the same checker as the point results.

--build [BDModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-match"))
import check_match as supplier
from check_match import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-depth"
SAVED = ROOT / "verification/bsd-depth"
PREFIX = "BD"
ENTRY, MODEL, RESULT = (NS + n for n in ("bd_return", "bd_model", "BDResult"))
LEDGER_KEY = "match_summary_sha256"
BSD_LEDGER = "daf7bca65a0ae101cf90f36e4ef48c380a63395c3bc3d6eaab0573f00331983a"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM, AXIS = PROFILE + "IntrinsicSum", PROFILE + "OrbitPlane.Aligned"
MUL = NS.removesuffix("RH.") + "am_mul"

ROUTES = {
    "bd_return": ("polar_select", "bm_result", "bd_roots", "bd_law", "bd_range"),
    "bd_model": ("bd_return", "polar_closed", "polar_recover"),
    "bd_both": ("bd_keep", "bd_pair_star", "diagonal_iff", "unit_central_both"),
    "bd_pair_star": ("sixth_cube", "sixth_norm"),
    "bd_pairs": ("bp_pair",),
    "bd_casimir": ("shift_square",),
    "bd_trace": ("bd_casimir", "bsd_prime_trial", "hv_unique"),
    "bd_order": ("bd_trace",),
    "bd_expand": ("bd_factor", "bd_trace"),
    "bd_unique": ("bd_sample", "bd_read", "bsd_prime_trial"),
    "bd_cubic": ("bm_zero", "bsd_hidden"),
    "bd_roots": ("sixth_pair", "bd_pairs", "bd_both", "bd_expand", "bd_unique", "bd_order"),
    "bd_signed": ("bd_start", "bd_expand", "bd_unique", "bd_order"),
    "bd_law": ("bd_signed", "bsd_balance", "bd_both", "bd_cubic", "bd_six", "bd_order"),
    "bd_bound": ("bd_local", "bi_shift", "bsd_prime_trial"),
    "bd_norm": ("bd_norm_area", "bi_polynomial", "bi_shift"),
    "bd_primes": ("count_common_multiple", "count_prime_factor", "root_split",
                  "gaussian_split_norm", "count_prime_norm"),
    "bd_range": ("bd_center", "bd_above", "bd_primes", "bd_norm", "bd_bound", "bi_shift_total"),
}
STATEMENTS = {
    "bd_return": ("BDResult",),
    "bd_model": ("BDResult",),
    "BDResult": ("BMResult", "BDRead", "BDLaw", "BDRoots", "BDRange", "BSDCubic", "HVSequence"),
    "BDRead": (SUM, MUL),
    "BDExpansion": ("BDRead", "HVAt", SUM, MUL),
    "BDRoots": ("BDRead", "BDKeep", "Critical", "NormAt", "BSDOrderOne", "BDExpansion", SUM, MUL),
    "BDLaw": ("HVCopy", "HQTwin", "BDRead", "Casimir", "HVAt", "BDKeep", "BSDOrderOne",
              "BMRank", "BSDRankOne", "BDExpansion", "FibrePoint", "UnitField", SUM, MUL),
    "bd_signed": ("BDRead", "BSDBalance", "BDExpansion", "BSDRankOne", MUL),
    "BDRange": ("CountPrime", "PrimeEquation", "Smaller", "HVSequence", "HVAt", "BIShift",
                "NormAt", SUM, MUL),
    "bd_center": ("BIShift", SUM, AXIS),
    "bd_both": ("BDKeep", "SixthPair", SUM, AXIS),
    "bd_order": ("BDRead", "BSDOrderOne"),
    "bd_unique": ("BDExpansion",),
    "bd_cubic": ("BSDCubic", "BDRead", "BSDOrderOne", "FibrePoint", "UnitField"),
    "bd_bound": ("PrimeEquation", "NormAt", "BIShift", SUM),
}
INDEPENDENT = {
    "BDKeep": ("BDRead", "HVAt", "SixthPair", "BSDHidden", "BMRank", "BSDOrderOne", "FibrePoint", SUM, MUL),
    "BDRead": ("BDKeep", "HVAt", "SixthPair", "Casimir", "BMRank", "BSDOrderOne", "FibrePoint"),
    "BDExpansion": ("BDKeep", "SixthPair", "BMRank", "BSDOrderOne", "BSDHidden", "FibrePoint"),
    "bd_both": ("HVAt", "BDRead", "BSDOrderOne", "BMRank", "FibrePoint"),
    "bd_unique": ("BDKeep", "bd_expand", "bd_roots", "BSDOrderOne", "BMRank", "SixthPair"),
    "bd_norm": ("BDKeep", "bd_bound", "BDRead", "BSDOrderOne", "BMRank"),
    "bd_bound": ("BDKeep", "bd_norm", "BDRead", "BSDOrderOne", "BMRank"),
    "bd_primes": ("BIShift", "HVSequence", "BMRank", "BSDOrderOne", "BDRead"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed chord reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed chord files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed chord kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
