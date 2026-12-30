"""Audit the local counts and the column comparison using the same checker as the point results.

--build [BQModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-height"))
import check_height as supplier
from check_height import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-local"
SAVED = ROOT / "verification/bsd-local"
PREFIX = "BQ"
ENTRY, MODEL, RESULT = (NS + n for n in ("bq_return", "bq_model", "BQResult"))
LEDGER_KEY = "height_summary_sha256"
BSD_LEDGER = "7b16a151d1b84e931bab39c13fb73a450ae2883cb8d3fe25b192e00831a47200"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM, AXIS = PROFILE + "IntrinsicSum", PROFILE + "OrbitPlane.Aligned"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"
POWER = NS.removesuffix("RH.") + "rpow_at"

ROUTES = {
    "bq_return": ("polar_select", "bq_result", "bh_one", "bh_descent", "bq_count", "bq_order"),
    "bq_model": ("bq_return", "polar_closed", "polar_recover"),
    "bq_result": ("bh_result", "bq_two", "bq_exchange", "bq_critical", "bq_prime", "bm_zero",
                  "bq_select", "bsd_chord"),
    "bq_two": ("count_read_next", "bq_diagonal", "bq_hit", "bq_reduce"),
    "bq_select": ("bq_away", "bq_two", "bq_center", "bq_count"),
    "bq_away": ("bq_grid", "bq_hits", "bqh_back", "bq_three", "bp_square_gap", "bhc_prime"),
    "bq_grid": ("residue_exists", "residue_unique", "bq_cell_unique", "smaller_cancel"),
    "bq_count": ("count_read_exists", "count_read_unique", "bq_hit_move", "bq_decide",
                 "residue_exists", "residue_unique", "bq_point_move", "bq_reduce"),
    "bq_critical": ("bhc_square", "count_prime_three", "count_euclid", "residue_dvd_transport",
                    "bsd_eight"),
    "bq_exchange": ("bm_order", "bp_filter", "bp_blank", "bp_separate", "bg_anchor"),
    "bq_shift": ("bq_column", "area_step", "hj_step_unique", "bi_polynomial", "bi_area_row"),
    "bq_area": ("bq_unique", "bq_shift", "bq_center"),
    "bq_order": ("bsd_prime_trial", "bd_center", "hv_unique", "bi_shift", "bi_shift_total"),
    "bq_affine": ("bq_match", "bq_unique", "bq_shift"),
    "bq_bound": ("bq_first", "bq_fibre", "bq_pack", "bqp_partition", "bqp_join", "bqp_empty"),
    "bq_fibre": ("bq_few", "bq_observe", "bq_roots", "bq_blank", "bsd_factor"),
    "bq_power": ("continuant_first", "continuant", "bq_box_mul", "bq_box_diff", "bq_repeat"),
    "bq_terms": ("bq_box_trace", "bq_power"),
    "bq_prime": ("bq_bound", "bq_terms", "bq_affine", "bq_critical", "bq_grid", "bq_count", "bq_area", "bq_order", "bq_distinguish"),
}
STATEMENTS = {
    "bq_return": ("BQResult",),
    "bq_model": ("BQResult",),
    "BQResult": ("BHResult", "BHOne", "BSDCubic", "BQCount", "BQCritical", "BQPrime", "BQArea",
                 "BDLaw", "BDRoots", "BSDOrderOne", "BIShift", "BQExchange", "HVSequence"),
    "BQExchange": ("BHReach", "BJPoint", "BGPair", "BMFit"),
    "BQPoint": (CUBE, SUM, MUL, "CongruentCount"),
    "BQCell": (SUM, "CountDivision"),
    "BQHit": ("BQCell", "BQPoint"),
    "BQGrid": ("Within", "Smaller", "BQCell"),
    "BQCount": (MUL, "CountRead", "BQHit", SUM),
    "BQCritical": ("BQPoint", "CountDvd", MUL, SUM),
    "BQArea": ("BIShift", "HVAt", AXIS, MUL, SUM),
    "BQRepeat": ("NormStep", SUM),
    "BQTerms": ("BQRepeat", "NormStep", POWER, "Box", SUM, MUL),
    "bq_bound": ("BQGrid", "CountRead", "BQHit", "Smaller", "FibrePoint"),
    "BQPrime": ("BQTerms", "Smaller", "BQCritical", "CountRead", "BQHit", "HVAt", "BQGrid", "BQCount", "BQArea", "HVNext", "HVId", "HVSequence",
                "PrimeEquation", "NormAt", "BSDOrderOne", "BIShift"),
    "bq_two": ("BQCount", CUBE),
    "bq_select": ("BIShift", "HVNext", "BQCount", "FibrePoint", "CountPrime"),
    "bq_distinguish": ("BQArea", "BIShift", "BSDOrderOne"),
    "bq_exchange": ("BQExchange", "BHOne", "BHReach", "BSDOrderOne"),
}
COLUMNS = ("HVNext", "HVAt", "BIShift", "BSDOrderOne", "BMFit", "BQArea", "BDLaw")
POINTS = ("BQCell", "BQPoint", "BQCount", "BQHit", "BQCritical", "BHReach", "BJTrace")
INDEPENDENT = {
    "BQCell": COLUMNS + ("BQPoint",),
    "BQGrid": COLUMNS + ("BQPoint", "BQHit"),
    "BQPoint": COLUMNS + ("BQCell", "BQCount", "BQCritical", "BQExchange", "BHReach"),
    "BQCount": COLUMNS + ("BQCritical", "BQExchange", "BHReach"),
    "BQCritical": COLUMNS + ("BQCount", "BQExchange", "CountPrime"),
    "BQArea": POINTS + ("BSDOrderOne", "BQExchange"),
    "BQExchange": ("BQCount", "BQCritical", "HVAt", "BSDOrderOne", "BQArea", "BJTrace"),
    "bq_count": COLUMNS + ("BQCritical", "BQExchange"),
    "bq_two": COLUMNS + ("BQCritical", "BQExchange"),
    "bq_away": COLUMNS + ("BQCritical", "BQExchange"),
    "BQRepeat": POINTS + COLUMNS + ("Box", POWER, "BQTerms"),
    "BQTerms": POINTS + COLUMNS,
    "bq_bound": COLUMNS + ("BQTerms", "BQRepeat"),
    "bq_column": POINTS,
    "bq_area": POINTS,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed generation reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed generation files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed generation kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
