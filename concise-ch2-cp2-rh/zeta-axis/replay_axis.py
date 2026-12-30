"""Check the direct diagonal comparison with one guarded worker."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "trace-powers"))
from replay_powers import POWERS
from trace_audit import Audit, require, run

PROOFS = [HERE / ("RHZeta" + name + ".lean") for name in
          ("Index", "Arithmetic", "Diagonal", "Readings", "Return")]
GROUPS = ["zeta_index", "zeta_axis", "zeta_square", "zeta_diagonal", "zeta_section",
          "zeta_solution", "zeta_face", "zeta_return", "zeta_model"]
DEFS = {"CountAt", "AxisSection", "AxisReadings"}


def check_links(deps):
    require({"zeta_live", "rc_injective", "ag_rows"} <= deps["zeta_index"], "Index proof incomplete")
    require({"gaussian_trace", "ri_half_unique", "rc_induct", "gaussian_real"}
            <= deps["zeta_axis"], "Positive axis not identified")
    require({"zeta_add", "zeta_mul", "norm_unique"} <= deps["zeta_square"], "Missing multiplication")
    require({"ac_compact", "ap_unique", "hs_pair_product", "zeta_square", "zeta_mul"}
            <= deps["zeta_diagonal"], "Missing table calculation")
    require({"zeta_diagonal", "zeta_index", "ac_total"} <= deps["zeta_section"],
            "Inadequate finite comparison")
    require({"zeta_solution", "hs_both_inputs", "axisread_level", "unitrow_readback"}
            <= deps["zeta_face"], "Single-face comparison is missing")
    require({"zeta_face", "zeta_section", "zeta_axis", "polar_select", "polar_recover", "hs_member_rule"}
            <= deps["zeta_return"], "Missing return or recovered axis")
    require({"zeta_return", "hs_model_base", "hs_constructed_closure", "axisread_level", "hs_member_read"} <= deps["zeta_model"], "Missing example")
    for key in GROUPS:
        require(not deps[key] & {"PrimeBand", "Critical", "TraceApproach", "TraceDecay", "PathTrace",
                                 "PrimeEquation", "PowerApproximation", "approach_witness"},
                "Unexpected trace, convergence or prime premise")


AXIS = Audit("zeta-axis", "trace-powers",
             "5c0a720b61f1a1ba5234d7c151dab7a3e6d46298e467e161268edc75f8646b81",
             PROOFS, GROUPS, DEFS, check_links, (*POWERS.preceding, POWERS), HERE / "Readback.lean.inc")


if __name__ == "__main__":
    run(AXIS)
