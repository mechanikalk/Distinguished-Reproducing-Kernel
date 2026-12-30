"""Audit the coefficient products using the same checker as the point results.

--build [BXModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-local"))
import check_local as supplier
from check_local import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-product"
SAVED = ROOT / "verification/bsd-product"
PREFIX = "BX"
ENTRY, MODEL, RESULT = (NS + n for n in ("bx_return", "bx_model", "BXResult"))
LEDGER_KEY = "local_summary_sha256"
BSD_LEDGER = "49877a5a63bf2e6c0dc96283b591be0a3ae813e376b9c801f574a99144ef41e1"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM, AXIS = PROFILE + "IntrinsicSum", PROFILE + "OrbitPlane.Aligned"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"
POWER = NS.removesuffix("RH.") + "rpow_at"

COUNT = NS.removesuffix("RH.") + "rc_count"

ROUTES = {
    "bx_return": ("polar_select", "bx_result", "bq_result", "bh_one", "bq_exchange", "bq_prime"),
    "bx_model": ("bx_return", "polar_closed", "polar_recover"),
    "bx_result": ("bq_result", "bx_coefficients", "bx_second", "bm_zero"),
    "bx_coefficients": ("bx_rule", "bx_least", "bx_exists", "bx_box", "bx_unique", "bx_blank",
                        "bx_multiply", "count_prime_three"),
    "bx_block_exists": ("multiplicity_greatest", "multiplicity_support", "read_no_back"),
    "bx_block_same": ("bx_block_info", "tally_unique", "multiplicity_power", "tally_product"),
    "bx_strip": ("bx_local_move", "bx_count_move", "bx_critical_move", "bx_repeat_move",
                 "count_euclid", "multiplicity_power", "packet_commute"),
    "bx_exists": ("bx_block_exists", "bx_local_exists", "row_count_descent", "cd_drop"),
    "bx_unique": ("bx_strip", "bx_local_unique", "bx_repeat_unique", "bx_block_same", "bx_unit"),
    "bx_box": ("bq_box_mul", "bx_local_box"),
    "bx_multiply": ("count_euclid", "bhc_assoc", "bx_induct"),
    "bx_rule": ("bx_separate", "bx_extend", "bx_attach", "bx_scale", "bx_unique", "bx_blank"),
    "bx_least": ("row_count_descent", "count_prime_factor", "bx_exists", "bx_unique"),
    "bx_second": ("continuant", "continuant_first", "bx_repeat_unique", "bx_blank"),
}
STATEMENTS = {
    "bx_return": ("BXResult",),
    "bx_model": ("BXResult",),
    "BXResult": ("BHResult", "BHOne", "BSDCubic", "BQCount", "BQCritical", "BQPrime",
                 "BXCoefficients", "BDLaw", "BDRoots", "BQArea", "BXSecond", "BSDOrderOne",
                 "BIShift", "BQExchange", "HVSequence"),
    "BXCoefficients": ("BXProduct", "BXRule", COUNT, "Box", "CountDvd", "CountCoprime", MUL),
    "BXBlock": ("CountPrime", POWER, COUNT, "CountDvd", MUL),
    "BXLocal": ("BQCritical", "BQCount", "BQRepeat", SUM),
    "BXProduct": ("BXBlock", "BXLocal", MUL),
    "BXRule": ("CountPrime", "CountDvd", "BQCritical", "BQCount", SUM, MUL),
    "BXSecond": ("BXProduct", "BQRepeat", SUM),
    "bx_unique": ("BXProduct", "BQPrime"),
    "bx_multiply": ("BXProduct", "CountCoprime", MUL),
    "bx_box": ("BXProduct", "Box"),
    "bx_least": ("BXProduct", "BXRule"),
}
OBSERVATIONS = ("Box", "BXCoefficients", "BQExchange", "BSDOrderOne", "BDLaw", "BIShift", "BQArea",
                "BQTerms", "BQPrime", "BHReach")
INDEPENDENT = {
    "BXBlock": OBSERVATIONS + ("BQCount", "BQCritical", "BQRepeat", "BXLocal", "BXRule"),
    "BXLocal": OBSERVATIONS + ("BXBlock", "BXRule", POWER),
    "BXProduct": OBSERVATIONS + ("BXRule", "CountCoprime", "CountMultiplicity"),
    "BXRule": OBSERVATIONS + ("BXBlock", "BXLocal", "BXProduct", "BQRepeat", "NormStep", POWER),
    "bx_strip": OBSERVATIONS + ("BXRule", "bx_unique"),
    "bx_multiply": OBSERVATIONS + ("BXRule", "bx_unique", "bx_strip"),
    "bx_box": ("BXRule", "bx_unique", "bx_multiply"),
    "bx_unique": ("BXRule", "bx_multiply", "bx_box"),
    "bx_rule": ("bx_least", "bx_multiply"),
    "bx_least": ("bx_rule", "bx_multiply"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed local count reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed local count files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed local count kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
