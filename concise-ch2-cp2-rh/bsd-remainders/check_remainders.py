"""Audit the signed contributions at all large prime spacings.

--build [BRmModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-smooth"))
import check_smooth as supplier
from check_smooth import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-remainders"
SAVED = ROOT / "verification/bsd-remainders"
PREFIX = "BRm"
ENTRY, MODEL, RESULT = (NS + n for n in ("brm_return", "brm_model", "BRmResult"))
LEDGER_KEY = "smooth_summary_sha256"
BSD_LEDGER = "75282e8c0579e824c8f139728196cc823afc11076789bdb2ad641c1a2ebc4a71"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "brm_return": ("polar_select", "brm_result", "bsm_result"),
    "brm_model": ("brm_return", "polar_closed", "polar_recover"),
    "brm_result": ("bsm_result", "bu_reading", "bo_layer", "bcv_first", "brm_weight",
                   "brm_absolute", "brm_short", "brm_detect", "brm_join", "brm_marks",
                   "bwn_shift", "bwn_chord", "bwn_square", "brm_square"),
    "brm_parts": ("bk_interpolate",),
    "brm_data": ("brm_parts", "bk_at_data", "residue_unique", "bx_division_move", "bo_prefix"),
    "brm_weight": ("defect_assoc", "be_both", "be_mono", "bq_box_mul"),
    "brm_point": ("bds_finite", "ba_lower", "be_drop"),
    "brm_price": ("brm_point", "bk_interpolate", "residue_unique", "ba_triangle_scan", "be_mono"),
    "brm_budget": ("bqr_term", "bk_total_prefix", "bk_sum", "bds_fold", "ba_triangle"),
    "brm_absolute": ("brm_price", "brm_budget", "bqr_sparse", "bqr_outside", "bqr_cost",
                     "brm_charge", "bsm_charge", "be_drop"),
    "brm_entry": ("brm_parts", "brm_data"),
    "brm_sum": ("brm_data", "brm_entry", "bsm_size", "bk_sum", "bqr_weight", "bqr_outside"),
    "brm_same": ("brm_data", "bqr_outside", "bk_same"),
    "brm_join": ("bsm_packet", "brm_sum", "bsm_outer", "bsm_split", "defect_assoc"),
    "brm_rest": ("brm_join", "brm_same", "bk_same"),
    "brm_square": ("brm_absolute", "brm_join", "brm_rest", "bb_middle_half", "bq_box_diff", "be_plus"),
    "brm_copy": ("bqr_scan", "be_order", "be_mono", "cd_trans"),
    "brm_short": ("bqr_cover", "bfs_order", "bfs_thin", "brm_copy", "bsm_absolute"),
    "brm_sample": ("bsm_room", "bb_middle_after", "be_mono", "bds_harmonic_add"),
    "brm_blank": ("bk_zero", "bqr_scan"),
    "brm_detect": ("brm_short", "brm_sample", "brm_blank", "bsm_packet", "bsm_twice",
                   "bsm_at", "bsm_read", "bsm_identify", "bb_middle_after"),
    "brm_marks": ("bsm_pair", "bcv_first", "brm_absolute", "brm_join",
                  "bb_middle_after", "bqr_weight", "bsm_end"),
}
STATEMENTS = {
    "BRmResult": ("BSmResult", "BUCoeff", "BUMask", "BORepeat", "BODiv", "BOAgree",
                  "BOData", "BOScan", "BOTotal", "CountPrime", "CountDvd", "CountDivision",
                  "BRmPast", "BRmEnd", "BSmSize", "Box", "BFsKeep", "BAOnes", "BKAt", "BLAt",
                  "BLWeight", "BVPick", "BGdPath", "BUSpan", "BVInsert", "CountRead", "BVLeft",
                  "BOFades", "Within", COUNT, ROW, SUM, MUL),
    "BRmEnd": ("CountDivision", "BOScan", SUM, MUL),
    "BRmPast": ("CountDivision", "BOTotal", ROW, SUM, MUL),
    "brm_parts": ("BKAt", "BRmEnd", "BRmPast", SUM),
    "brm_weight": ("BCrSmall", "Box", "BOScan", "CountDivision", MUL),
    "brm_point": ("BCrSmall", "Box", "BOScan", "BOTotal", "BAOnes"),
    "brm_price": ("BCrSmall", "Box", "BRmEnd", "BKAt", "BAOnes"),
    "brm_charge": ("BRmEnd", "BAOnes", "BLAt", "BFsKeep", "Box"),
    "brm_budget": ("BAOnes", "BLAt", "BQrOuter", "Within", MUL),
    "brm_absolute": ("BCrSmall", "Box", "BRmEnd", "BSmSize", "CountPrime", "Within", MUL),
    "brm_sum": ("BRmPast", "BRmEnd", "BSmSize", "BLAt", "BAOnes", "CountPrime", "Box", SUM),
    "brm_join": ("BRmPast", "BRmEnd", "BSmSize", "BODiv", "BKAt", "BOTotal", "Box", SUM),
    "brm_square": ("BWnSquare", "BCrSmall", "BODiv", "BKAt", "BRmPast", "CountPrime", "CountDvd",
                   "BFsKeep", "Box", "Within", SUM, MUL),
    "brm_short": ("BUCoeff", "BORepeat", "BSmSize", "BAOnes", "BLAt", "CountPrime", "Within", "Box", MUL),
    "brm_sample": ("CountPrime", "Within", MUL, SUM),
    "brm_detect": ("BUCoeff", "BORepeat", "BOData", "BOAgree", "BLWeight", "BODiv", "BSmSize",
                   "Box", "BAOnes", "BKAt", "BLAt", "CountPrime", "CountDvd", "Within", MUL, SUM),
    "brm_marks": ("BUCoeff", "BORepeat", "BVPick", "BGdPath", "BVLeft", "CountRead", "BVInsert",
                  "BUSpan", "BLWeight", "BODiv", "BRmEnd", "BRmPast", "BSmSize", "Box",
                  "BKAt", "BLAt", "CountPrime", "CountDvd", "Within", MUL, SUM),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + GROWTH + ("BUFree", "BUCoeff", "BGdPath")
       for n in ("BRmPast", "BRmEnd", "brm_data", "brm_parts", "brm_weight", "brm_point",
                 "brm_price", "brm_charge", "brm_budget", "brm_absolute", "brm_entry", "brm_sum", "brm_same",
                 "brm_join", "brm_rest", "brm_square", "brm_copy", "brm_sample", "brm_blank")},
    **{n: RANK + ("BUFree", "BGdPath", "brm_square") for n in ("brm_short", "brm_detect")},
    "brm_marks": CLAIMS + ("BOThin", "BOFades", "BWnSquare", "brm_square"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed smooth reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed smooth files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("brm_return", "brm_model")}
DIRECT["brm_return"] = ("polar_select", "brm_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse brm_result without the brm_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed smooth kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bsm_result directly. Compare every inherited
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
