"""Audit the order test by repeated divisor sums using the same checker as the point results.

--build [BOModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-rotation"))
import check_rotation as supplier
from check_rotation import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-order"
SAVED = ROOT / "verification/bsd-order"
PREFIX = "BO"
ENTRY, MODEL, RESULT = (NS + n for n in ("bo_return", "bo_model", "BOResult"))
LEDGER_KEY = "rotation_summary_sha256"
BSD_LEDGER = "b3dc53a4b4a43bc0c4b1a87c6e8d9112f07f0a9294714cba4ce6a7662b4f1caf"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"


ROUTES = {
    "bo_return": ("polar_select", "bo_result", "bt_result", "bo_order"),
    "bo_model": ("bo_return", "polar_closed", "polar_recover"),
    "bo_order": ("bo_escape", "bo_both", "bo_arithmetic", "bo_bound", "bo_reading",
                 "bo_present", "bo_step"),
    "bo_arithmetic": ("bo_law", "bo_one", "bo_two", "bo_pred", "bo_zero"),
    "bo_law": ("bn_square", "bn_lift"),
    "bo_bound": ("bo_balance", "bo_stock", "bo_labels", "bo_negative", "divisor_read_exists"),
    "bo_balance": ("bo_consume", "bo_transfer"),
    "bo_consume": ("bo_remove", "bn_lift"),
    "bo_labels": ("bt_by",),
    "bo_remove": ("bt_take",),
    "bo_reading": ("bo_recover", "bo_replace", "bo_count", "bo_supply", "bo_rule", "bo_blank"),
    "bo_count": ("bo_prime", "bt_at"),
    "bo_prime": ("bo_prime_step", "bo_before"),
    "bo_recover": ("bo_layers", "bo_total_iff", "bo_index", "bo_second"),
    "bo_layers": ("bo_div_iff", "bo_layer", "bo_last"),
    "bo_total_iff": ("bo_sum_iff", "bo_back", "bo_forward"),
    "bo_back": ("row_count_descent", "bo_prefix", "bo_exists"),
    "bo_replace": ("bo_layers", "bo_thin", "bo_box"),
    "bo_step": ("bo_advance", "bo_more"),
}
STATEMENTS = {
    "bo_return": ("BOResult",),
    "bo_model": ("BOResult",),
    "BOResult": ("BTResult", "BNFamily", "BWArithmetic", "BWTriple", "BTLocal",
                 "BYCounts", "BTPoints", "BTLine", "BOOrder", SUM, MUL, CUBE),
    "BOOrder": ("BOArithmetic", "BOBound", "BOReading", "BOIndependent", "BOEscape",
                "BOClaim", "BORuleClaim", "BOStepClaim"),
    "BOReading": ("BOData", "BOAgree", "BORepeat", "BOThin", "BOFades", "BOTotal",
                  "BXRule", "BXProduct", "BQCount", SUM),
    "BOArithmetic": ("BOChain", "BNLaw", "BOChoice", "BNPoints", "BOIndependent"),
    "BOBound": ("DivisorRead", "BOIndependent", "Within", SUM),
    "BOChain": ("BNBase", "BNLift", "BOLeft", "BORight", SUM),
    "BOIndependent": ("BOChain",),
    "BOEscape": ("BWCover", "BWChord", "BZPair", "BJPoint"),
    "BOAdvance": ("BOChain", "BOChoice"),
    "BOLeft": ("BJPoint", SUM),
    "BORight": ("BZDual",),
    "BOScan": ("CountDvd", SUM),
    "BORepeat": ("BODiv", SUM),
    "BODiv": ("BOScan",),
    "BOTotal": ("BOScan",),
    "BOThin": ("Within", "Box", "BOTotal", MUL),
    "BOFades": ("BOThin", "BORepeat"),
    "BOClaim": ("BOIndependent", "BOFades", "BXProduct"),
    "BORuleClaim": ("BXRule", "BOIndependent", "BOThin", "BOData", "BORepeat"),
    "BOStepClaim": ("BOAdvance", "BORepeat", "BOThin", "BODiv", "BXProduct"),
    "bo_present": ("BOClaim", "BORuleClaim"),
    "bo_step": ("BOClaim", "BOStepClaim"),
}
POINTS = ("BJPoint", "BZDual", "BOIndependent", "BNBase", "BOChoice", "BTDivisor")
COEFF = ("BXProduct", "BXRule", "BQCount", "BTMark", "BTShift")
ORDER = ("BOFades", "BOThin", "BORepeat", "BOScan")
INDEPENDENT = {
    "BOIndependent": COEFF + ORDER + ("BOEscape", "BOBound", "BOClaim"),
    "BOEscape": COEFF + ORDER + ("BOIndependent", "BNBase", "BOClaim"),
    "BOFades": POINTS + COEFF + ("BOClaim",),
    "BOThin": POINTS + COEFF + ("BORepeat", "BOFades"),
    "BORepeat": POINTS + COEFF + ("BOTotal", "BOFades"),
    "BOScan": POINTS + COEFF + ("BORepeat", "BOThin"),
    "BORuleClaim": ("BOClaim", "BOFades", "BXProduct"),
    "BOStepClaim": ("BOClaim", "BOIndependent", "BOFades", "BXRule"),
    "bo_arithmetic": COEFF + ORDER,
    "bo_recover": COEFF + POINTS + ("BOFades", "BOThin"),
    "bo_replace": COEFF + POINTS,
    "bo_reading": POINTS + ("BOClaim",),
    "bo_bound": ORDER + ("BOClaim",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed rotation reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed rotation files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed rotation kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
