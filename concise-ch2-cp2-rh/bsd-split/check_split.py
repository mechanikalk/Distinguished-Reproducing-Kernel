"""Check the split readings of rational points against both previous ledgers."""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / d) for d in ("bsd-contact", "bsd-identity")]
import check_contact as contact
import check_identity as identity
from check_contact import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-split"
SAVED = ROOT / "verification/bsd-split"
PREFIX = "BS"
ENTRY, MODEL, RESULT = (NS + n for n in ("bs_return", "bs_model", "BSResult"))
BRANCH = sys.modules[__name__]
LEDGER_KEY = "predecessor_sha256"
BSD_LEDGER = {
    "bsd-contact": "e4f215eef058ef033cc7b090b83c3c74dd23c400bb78908755ebb6692f0ecfa5",
    "bsd-identity": "782e367ff559d8626507f634c6857cab5cf385b67ef10976c0d69286921d94d2",
}

ROUTES = {
    "bs_return": ("polar_select", "bp_result", "bs_obstruction", "bs_visible", "bs_reading"),
    "bs_model": ("bs_return", "polar_closed", "polar_recover"),
    "bs_visible": ("bi_split", "bsd_minor", "bsd_coefficient"),
    "bs_obstruction": ("bc_unit_test", "bc_iff"),
    "bs_reading": ("bsd_rational", "bs_equivalence", "bs_related", "bs_chords", "bs_four", "bs_point"),
    "bs_point": ("bs_norm", "bs_necessary", "bs_recover", "bc_iff"),
    "bs_necessary": ("bs_expand", "bs_unique", "bs_second", "bp_square_gap"),
    "bs_recover": ("bs_expand", "bs_half_parts", "bp_square_gap"),
    "bs_chords": ("bs_meet", "bs_cycle", "bp_repeat", "bs_intercept"),
    "bs_intercept": ("bs_value", "bs_neg_sq"),
    "bs_value": ("bs_line", "bs_residual", "bp_gap"),
    "bs_related": ("bp_slope", "bs_move_contact"),
    "bs_cycle": ("bs_pair", "bs_strip", "bs_inverse"),
    "bs_equivalence": ("bs_strip", "bs_inverse"),
    "bs_four": ("bs_neutral", "bs_move_contact"),
}
STATEMENTS = {
    "bs_return": ("BSResult",),
    "bs_model": ("BSResult",),
    "BSResult": ("BPResult", "BSReading", "BSVisible", "HVCopy", "HQTwin", "BIBalance",
                 "BPSquare", "BPTrace", "BPFromContact", "BSDCubic", "FibrePoint"),
    "BSReading": ("BSFour", "BSEquivalence", "BSChords", "BSPoint", "BSAgree", "BSRelated"),
    "BSVisible": ("BISplit", "HMEigen", "HTPair", "BSAgree", "BSDRankOne", "BSReading", "BSDHidden"),
    "BSPoint": ("BSFactor", "BPFromContact", "BSSquare", "BSRow", "BPTrace"),
    "BSChords": ("BPLineAt", "BPContact", "BPThird", "BSLine"),
    "BSLine": ("BSFactor", "BSIntercept", "BSRow", "BSAgree", "BPFromContact"),
    "BSRelated": ("BPThird", "BPLineAt", "BPFromContact"),
    "BSEquivalence": ("BSAgree",),
    "BSAgree": ("BSFactor", "BSSquare"),
    "BSSquare": ("BSRow",),
    "BSFour": ("BPFromContact", "BPVisit", "BSAgree", "BPSquare", "BPTrace", "IndexSum"),
}
INDEPENDENT = {
    "BSAgree": ("BPTrace", "BPFromContact", "BPContact", "FibrePoint", "BSRelated", "BSDHidden",
                "BIRankTwo", "HMEigen", "BCSecond"),
    "BSRelated": ("BSRow", "BSAgree", "BSSquare", "BPTrace", "BCSecond", "HMEigen"),
    "bs_equivalence": ("BPFromContact", "BSRelated", "BPTrace", "BCSecond"),
    "bs_value": ("BPFromContact", "BSAgree", "BSRelated", "bs_point"),
    "bs_necessary": ("bs_recover", "BPFromContact"),
    "bs_recover": ("bs_necessary", "BPFromContact"),
}


def summary(pkg):
    raw = (pkg.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER[pkg.HERE.name], "Changed reference for " + pkg.HERE.name)
    return json.loads(raw)


def predecessors():
    unique = {}
    for pkg in (contact, identity):
        sources = points.files(pkg=pkg)
        require(fingerprints(sources) == summary(pkg)["sources"], "Changed " + pkg.HERE.name + " sources")
        for p in sources:
            require(unique.setdefault(p.stem, p) == p, "Conflicting module " + p.name)
    return list(unique.values())


def check_predecessors(data, records):
    for pkg in (contact, identity):
        raw = gzip.decompress((pkg.SAVED / "kernel.json.gz").read_bytes())
        require(sha(raw) == summary(pkg)["kernel_sha256"], "Changed kernel for " + pkg.HERE.name)
        rows, proofs, *_ = json.loads(raw)
        for table, previous in ((data, rows), (records, proofs)):
            for row in previous:
                if row[0] in table:
                    require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    contact.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
