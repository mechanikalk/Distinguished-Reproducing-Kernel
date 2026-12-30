"""Audit the correspondence between deleting grid hits and divisor passes using the same checker as the point results.

--build [BVModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-general"))
import check_general as supplier
from check_general import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-removal"
SAVED = ROOT / "verification/bsd-removal"
PREFIX = "BV"
ENTRY, MODEL, RESULT = (NS + n for n in ("bv_return", "bv_model", "BVResult"))
LEDGER_KEY = "general_summary_sha256"
BSD_LEDGER = "be8292a93ca394794e94c281068436c0cdf57368a246a11cf6418376dd36f823"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

POWER = NS.removesuffix("RH.") + "rpow_at"


ROUTES = {
    "bv_return": ("polar_select", "bv_result", "bu_result", "bv_removal", "bv_example",
                  "bv_universal"),
    "bv_model": ("bv_return", "polar_closed", "polar_recover"),
    "bv_removal": ("bv_claim", "bv_realize", "bv_power", "bo_layer", "bv_compare"),
    "bv_compare": ("bv_sight", "bv_totals", "bv_fit", "bu_reading"),
    "bv_totals": ("bv_fit", "bo_total_iff", "bo_thin", "bo_recover"),
    "bv_sight": ("bv_copy", "bv_miss", "bv_pair", "bv_seen", "bv_witness", "bv_separate"),
    "bv_universal": ("bv_claim",),
    "bv_claim": ("bv_realize", "bu_reading", "bo_replace", "bo_layer"),
    "bv_realize": ("bv_forget", "bv_pick", "bv_fit", "bu_index"),
    "bv_forget": ("bu_closed", "bu_more", "bv_insert", "bu_old"),
    "bv_fit": ("bv_balance", "bv_loss", "bv_witness", "bv_single", "bu_reading",
               "bv_join", "bv_keep"),
    "bv_loss": ("bv_remove", "bv_first"),
    "bv_remove": ("bv_seen", "bv_cut", "bt_take", "bv_avoid", "bv_scan"),
    "bv_seen": ("bv_hit", "bv_reduce"),
    "bv_reduce": ("count_inverse",),
    "bv_square": ("count_euclid",),
    "bv_hit": ("bv_mul", "bv_add", "bv_diff", "bv_square", "bu_error"),
    "bv_avoid": ("bv_apart", "bv_separate", "bq_cell_unique"),
    "bv_cut": ("bv_cell_same", "bv_unique"),
    "bv_witness": ("bt_supply",),
    "bv_example": ("bv_fit", "bu_origin", "bv_origin", "bu_torsion", "bu_regular"),
    "bv_power": ("bv_proper", "bv_prefix", "count_prime_factor", "bo_prefix"),
}
STATEMENTS = {
    "bv_return": ("BVResult",), "bv_model": ("BVResult",),
    "BVResult": ("BUResult", "BVRemoval", "BVExample", "BUBSD", "BVClaim", "BUMask", "Whole"),
    "BVSight": ("BVOutside", "BVMarked"),
    "BVCompare": ("BVList", "BVSight", "BORepeat", "BUCoeff", "BVFit", "BOAgree", "BOTotal",
                  "BOThin"),
    "BVRemoval": ("BVCompare", "BVList", "BVLoss", "BUChain", "BVPick", "BUMask", "BUClaim", "BVClaim",
                  "BORepeat", "BUCoeff", "BOData", "BVUpdate", "BVFit", "BUIndependent",
                  "BVRealize"),
    "BVNull": ("CountDvd", "Whole", MUL), "BVAt": ("BVNull", SUM),
    "BVCell": ("BQCell", "Smaller", "BVAt"), "BVOutside": ("CountPrime", "CountDvd"),
    "BVList": ("BUPoint", "BVFresh", "BVInsert", SUM),
    "BVMarked": ("BVCell",), "BVLeft": ("BUHit", "BVMarked"),
    "BVTally": ("BVLeft", "CountRead", MUL, SUM),
    "BVLoss": ("BVOutside", "BUCount", "BVTally", SUM),
    "BVFit": ("BVOutside", "BVTally", SUM),
    "BVPick": ("BUPoint", "BUFree", "BUSpan", "BVInsert", SUM),
    "BVRealize": ("BVPick", "BVFit"), "BVOne": ("BVInsert",),
    "BVClaim": ("BORepeat", "BUCoeff", "BVRealize", "BOThin"),
    "BVExample": ("BVList", "BVOne", "BVPick", "BUMask", "BORepeat", "BUCoeff", "BVFit"),
    "BVUpdate": ("CountPrime", POWER, MUL, "BODiv", SUM),
    "bv_power": ("BOData", "CountPrime", POWER, "BODiv", SUM),
    "bv_fit": ("BVList", "BORepeat", "BUCoeff", "BVFit", "BUMask"),
    "bv_realize": ("BORepeat", "BUCoeff", "BUIndependent", "BVRealize"),
    "bv_claim": ("BUClaim", "BVClaim"), "bv_universal": ("BUBSD", "BVClaim"),
}
DEPTH = ("BORepeat", "BUCoeff", "BODiv")
SIZE = ("BOFades", "BOThin", "BOTotal")
CHOICES = ("BUFree", "BUChain", "BUIndependent", "BVPick", "BUSpan")
CLAIMS = ("BUClaim", "BUBSD", "BUStep", "BVClaim")
INDEPENDENT = {
    "BVSight": DEPTH + SIZE + CHOICES + CLAIMS + ("BVFit", "BVLoss", "BVTally", "BUCount"),
    "bv_sight": DEPTH + SIZE + CHOICES + CLAIMS + ("BVFit", "BVLoss", "BVTally", "BUCount"),
    "bv_totals": CHOICES + CLAIMS + ("BVRealize", "BVSight"),
    "BVList": DEPTH + SIZE + CHOICES + CLAIMS + ("BVCell", "BVFit"),
    "BVPick": DEPTH + SIZE + CLAIMS + ("BVCell", "BVFit", "BUIndependent", "BUChain"),
    "BVLoss": DEPTH + SIZE + CHOICES + CLAIMS + ("BVFit",),
    "bv_loss": DEPTH + SIZE + CHOICES + CLAIMS + ("BVFit",),
    "BVFit": DEPTH + SIZE + CHOICES + CLAIMS + ("BVList", "BVLoss", "BUCount"),
    "bv_fit": CHOICES + CLAIMS + ("BVRealize",),
    "BVRealize": DEPTH + SIZE + CLAIMS + ("BUIndependent", "BUChain", "BVList"),
    "BVClaim": ("BUIndependent", "BOFades", "BUClaim", "BUBSD", "BUStep"),
    "bv_origin": DEPTH + SIZE + CLAIMS + ("BVFit", "BVExample"),
    "BVUpdate": CHOICES + SIZE + CLAIMS + ("BUCoeff", "BORepeat", "BUPoint", "BVFit"),
    "bv_power": CHOICES + SIZE + CLAIMS + ("BUCoeff", "BORepeat", "BUPoint", "BVFit"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed general reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed general files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed general kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
