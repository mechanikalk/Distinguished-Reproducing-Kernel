"""Check the two readings of a squared shift against the BSD ledger."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-points"))
import check_points as points
from check_points import NS, LEDGER_KEY, BSD_LEDGER, predecessors, check_predecessors

CACHE = ROOT / ".build/bsd-identity"
SAVED = ROOT / "verification/bsd-identity"
PREFIX = "BI"
ENTRY, MODEL, RESULT = (NS + n for n in ("bi_return", "bi_model", "BIResult"))
BRANCH = sys.modules[__name__]

ROUTES = {
    "bi_return": ("polar_select", "bsd_result", "bi_law", "bi_balance", "bi_split", "bi_local"),
    "bi_model": ("bi_return", "polar_closed", "polar_recover"),
    "bi_balance": ("bi_rank", "bi_hidden_read", "bsd_minor", "bi_law"),
    "bi_rank": ("bi_line", "bi_signs", "bi_orthogonal", "hm_simple", "hm_propagate"),
    "bi_hidden_read": ("bi_gram", "sight_two", "bsd_one_cell"),
    "bi_law": ("bi_measure", "bi_change", "bi_target", "hv_live"),
    "bi_change": ("bi_gap", "bi_coincident", "hv_arithmetic", "bi_measure"),
    "bi_measure": ("bi_columns", "bi_areas", "bi_zero_area"),
    "bi_areas": ("bi_factor", "bi_mixed_diag", "bi_mixed_off", "bi_mixed_swap", "bi_det", "hv_area"),
    "bi_local": ("bi_polynomial", "bi_shift_total", "bsd_coefficient"),
    "bi_split": ("bi_orthogonal", "bi_signs", "bsd_minor"),
}
STATEMENTS = {
    "bi_return": ("BIResult",),
    "bi_model": ("BIResult",),
    "BIResult": ("BSDResult", "HVSequence", "HVCopy", "HQTwin", "BILaw", "BILocal",
                 "BIBalance", "BIRankTwo", "BISplit", "BIOrderTwo", "BSDHidden"),
    "BISplit": ("BSDRankOne", "BIRankTwo", "BISecond", "HVAt", "SameCell", "HTPair", "HMEigen"),
    "BIBalance": ("BISigned", "BIRankTwo", "BIOrderTwo", "BIArea", "BSDOrderOne", "BSDRankOne",
                  "HTPair", "HMEigen", "SameCell"),
    "BILaw": ("BIOrderTwo", "BITarget", "BIChange", "BISecond", "BIArea", "BSDOrderOne", "HVAt", "NormAt"),
    "BIChange": ("BISecond", "BIArea", "HVAt"),
    "BIOrderTwo": ("BISecond",),
    "BISecond": ("BIColumns", "Area"),
    "BIArea": ("BIColumns", "Area"),
    "BIColumns": ("BIPass", "Area"),
    "BIPass": ("HVMix",),
    "BIRankTwo": ("BISigned", "HTPair", "Area", "HMCore", "HMRead"),
    "BISigned": ("HMEigen", "HMCore"),
    "BILocal": ("BIShift", "HVAt"),
    "BIShift": ("Area",),
}
INDEPENDENT = {
    "BIRankTwo": ("BSDOrderOne", "HVAt", "BIColumns", "BIArea", "BIOrderTwo", "BSDHidden"),
    "BIOrderTwo": ("HMEigen", "HTPair", "BIRankTwo", "BSDHidden", "BSDOrderOne", "HVAt", "BIShift"),
    "BIArea": ("HMEigen", "BIRankTwo", "BSDHidden", "BSDOrderOne", "HVAt", "BIShift"),
    "BIShift": ("HMEigen", "BIRankTwo", "HVAt", "BIColumns", "BSDHidden", "BIArea"),
    "bi_measure": ("bi_balance", "bi_rank", "bsd_balance", "bsd_result"),
    "bi_rank": ("bi_law", "bi_measure", "bsd_balance", "bsd_result"),
    "bi_local": ("bi_areas", "bi_law", "bi_rank", "bsd_result"),
}

if __name__ == "__main__":
    points.main(BRANCH)
