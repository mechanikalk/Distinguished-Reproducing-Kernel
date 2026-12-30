"""Audit the divisor pass split by the prime factors of its spacings.

--build [BSmModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-square-grids"))
import check_square_grids as supplier
from check_square_grids import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-smooth"
SAVED = ROOT / "verification/bsd-smooth"
PREFIX = "BSm"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsm_return", "bsm_model", "BSmResult"))
LEDGER_KEY = "grids_summary_sha256"
BSD_LEDGER = "16117461b78c1a290fa78b46edf963d2a8ffb9bb3dceeef362e39031dfbf2bf5"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bsm_return": ("polar_select", "bsm_result", "bqr_result"),
    "bsm_model": ("bsm_return", "polar_closed", "polar_recover"),
    "bsm_result": ("bqr_result", "bu_reading", "bo_layer", "bk_unit", "bvi_view",
                   "rr_sign_square", "bsm_split", "bsm_outer", "bsm_packet", "bsm_change",
                   "bsm_each", "bsm_identify", "bsm_prior", "bsm_pair", "bsm_advance", "bo_more", "bfs_thin",
                   "bsm_growth", "bsm_square", "bwn_shift", "bwn_chord", "bwn_square"),
    "bsm_div_scan": ("bo_next", "bo_start"),
    "bsm_commute": ("bsm_div_scan", "bk_swap", "bds_pad", "bl_fold_scale", "be_scan_stride"),
    "bsm_one": ("ba_ones", "bfs_keep"),
    "bsm_multiple": ("bsm_one", "ba_fold_column", "bqr_single", "bk_zero", "bb_pass_value"),
    "bsm_one_at": ("bsm_one", "bqr_single"),
    "bsm_group": ("bsm_one_at", "bsm_multiple", "bsm_shift", "bo_prefix"),
    "bsm_each": ("bsm_group", "bfs_keep", "bk_at_data", "bo_exists"),
    "bsm_move": ("bsm_commute", "bds_flip", "bo_forward"),
    "bsm_shift": ("bsm_move", "bk_total_prefix", "bds_fold", "bk_same"),
    "bsm_divisors": ("bqr_term", "ba_fold_column"),
    "bsm_test": ("bsm_inner", "bqr_cover", "bfs_inside"),
    "bsm_factor": ("bsm_divisors", "bsm_inner", "bo_prefix"),
    "bsm_split": ("bsm_test", "bk_transfer", "bk_sum", "bfs_add"),
    "bsm_outer": ("bsm_factor", "bsm_shift", "bqr_weight", "bqr_cover"),
    "bsm_transfer": ("bsm_outer", "bsm_split", "bsm_test"),
    "bsm_size": ("bo_next", "be_plus"),
    "bsm_charge": ("bo_box", "be_neg"),
    "bsm_absolute": ("bqr_at", "bqr_sparse", "bqr_budget", "bqr_cost", "bqr_charge",
                     "bsm_charge", "bqr_outside", "biv_seen", "be_drop"),
    "bsm_packet": ("bsm_size", "bqr_outside", "bqr_weight", "bqr_scan"),
    "bsm_growth": ("bsm_transfer", "bqr_bound", "bsm_absolute", "bb_middle_half", "bq_box_diff"),
    "bsm_square": ("bsm_packet", "bsm_transfer", "bq_box_mul", "be_plus", "bb_middle_half"),
    "bsm_price": ("bo_prime_step", "bl_prime", "bl_reproduce"),
    "bsm_row": ("bsm_price", "bqr_prime"),
    "bsm_difference": ("bsm_row", "bqr_weight", "bqr_sum"),
    "bsm_change": ("bsm_difference", "bsm_outer", "bqr_weight"),
    "bsm_unscan": ("bo_exists", "bo_next"),
    "bsm_twice": ("bsm_unscan", "bk_empty"),
    "bsm_sample": ("bb_middle_after", "bsm_room", "bds_harmonic_add", "be_mono"),
    "bsm_at": ("bqr_single", "bqr_live", "bqr_unique", "bqr_fresh"),
    "bsm_read": ("bsm_difference", "bsm_outer", "bds_fold", "bqr_weight"),
    "bsm_identify": ("bsm_read", "bsm_at", "bsm_twice", "bsm_sample", "bds_change",
                     "bk_total_prefix", "bsm_test", "bo_exists"),
    "bsm_room": ("bqr_room", "bqh_back"),
    "bsm_places": ("bsm_room", "bqr_first", "bgd_one", "bgd_all", "bgd_jump",
                   "bl_prime", "bl_reproduce", "rr_sign_square", "bqr_miss", "bqr_test_prime"),
    "bsm_end": ("bo_cases", "bo_next"),
    "bsm_prior": ("bsm_places", "bsm_change", "bsm_end", "bsm_test"),
    "bsm_pair": ("bsm_places", "bsm_prior", "bb_middle_after", "bsm_test"),
    "bsm_advance": ("bsm_pair", "bu_advance", "bu_interval", "bv_pick", "bv_forget"),
}
STATEMENTS = {
    "BSmResult": ("BQrResult", "BOData", "BOAgree", "BUCoeff", "BUMask", "BORepeat", "BODiv", "BVPick",
                  "BUAdvance", "BUPoint", "BGdPath", "BVLeft", "CountRead", "BVInsert",
                  "BUSpan", "BLWeight", "RRReads", "CountPrime", "CountDvd", "Within",
                  "BFsKeep", "BOTotal", "BOScan", "BLAt", "BAOnes", "BKAt", "BOFades",
                  "BSmSize", "Box", COUNT, ROW, SUM, MUL),
    "BSmSize": (COUNT, ROW, SUM),
    "bsm_commute": ("BDsPass", "BODiv", "BOAgree", "BOData"),
    "bsm_group": ("BKAt", "BODiv", "BFsKeep", "CountDvd", "Within", ROW),
    "bsm_each": ("BKAt", "BODiv", "BFsKeep", "CountDvd", "Within", ROW),
    "bsm_pair": ("BVPick", "BUSpan", "BVInsert", "BUCoeff", "BORepeat", "BODiv",
                 "BGdPath", "BVLeft", "CountRead", "BKAt", "BLAt", "BLWeight", SUM),
    "bsm_shift": ("BODiv", "BLAt", "BOScan", ROW),
    "bsm_divisors": ("BAOnes", "BFsInside", "BQrOuter", "BACovers", "BODiv", "BFsKeep", ROW),
    "bsm_split": ("CountPrime", "CountDvd", "Within", "BFsKeep", "BKAt", "BOTotal", "BODiv", SUM),
    "bsm_outer": ("CountPrime", "CountDvd", "Within", "BFsKeep", "BKAt", "BODiv", "BLAt", ROW, MUL),
    "bsm_size": ("BSmSize", "BOScan", "Box"),
    "bsm_absolute": ("BSmSize", "BOThin", "Box", "BAOnes", "BLAt", "CountPrime", "Within", MUL),
    "bsm_growth": ("BOThin", "BODiv", "BSmSize", "Box", "BFsKeep", "BLAt", "BKAt",
                   "CountPrime", "CountDvd", "Within", MUL),
    "bsm_square": ("BWnSquare", "BODiv", "BSmSize", "Box", "BFsKeep", "BLAt", "BKAt",
                   "CountPrime", "CountDvd", "Within", MUL),
    "bsm_price": ("BLWeight", "BODiv", "CountPrime", SUM),
    "bsm_difference": ("BOData", "BLWeight", "BODiv", "BAOnes", "BLAt", "CountPrime", SUM),
    "bsm_unscan": ("BOData", "BOScan", "Within", ROW),
    "bsm_twice": ("BOData", "BOTotal", "Within", ROW),
    "bsm_sample": ("CountPrime", "Within", MUL),
    "bsm_at": ("BDsPass", "BAOnes", "BQrOuter", "CountDvd", "Within", MUL, ROW),
    "bsm_read": ("BOTotal", "BLWeight", "BKAt", "BLAt", "BAOnes", "BDsPass", SUM, ROW),
    "bsm_identify": ("BOData", "BOAgree", "BLWeight", "BODiv", "BKAt", "BLAt", "CountPrime",
                     "CountDvd", "Within", MUL, SUM),
    "bsm_change": ("BLWeight", "BODiv", "BKAt", "BLAt", "CountPrime", "CountDvd", SUM),
    "bsm_places": ("BUCoeff", "BORepeat", "BVPick", "CountPrime", "Within",
                   "BLWeight", "BLAt", "BGdPath", "BVLeft", "CountRead"),
    "bsm_prior": ("BVPick", "BUCoeff", "BORepeat", "BODiv", "BGdPath", "CountRead",
                  "BLWeight", "BKAt", "BLAt", "CountPrime", "CountDvd", "Within", SUM),
    "bsm_advance": ("BUAdvance", "BUPoint", "BUSpan", "BVInsert", "BUCoeff", "BORepeat",
                    "BODiv", "BGdPath", "BVLeft", "CountRead", "BLWeight", "BKAt", "BLAt", SUM),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + GROWTH + ("BUBSD", "BUClaim", "BGdTest", "BGdRank", "BUCoeff")
       for n in ("bsm_commute", "bsm_move", "bsm_shift", "bsm_divisors", "bsm_split",
                 "bsm_outer", "bsm_transfer", "BSmSize", "bsm_size", "bsm_packet",
                 "bsm_price", "bsm_row", "bsm_difference", "bsm_unscan", "bsm_twice",
                 "bsm_sample", "bsm_at", "bsm_read", "bsm_identify", "bsm_change", "bsm_group", "bsm_each")},
    **{n: RANK + ("BUBSD", "BUClaim", "BGdTest", "BGdRank", "BUCoeff", "BOFades")
       for n in ("bsm_absolute", "bsm_growth", "bsm_square")},
    **{n: CLAIMS + ("BOThin", "BOFades", "BViRead", "BGdRank", "BSmSize")
       for n in ("bsm_places", "bsm_prior", "bsm_pair", "bsm_advance")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed square grids reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed square grids files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bsm_return", "bsm_model")}
DIRECT["bsm_return"] = ("polar_select", "bsm_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bsm_result without the bsm_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed square grids kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bqr_result directly. Compare every inherited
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
