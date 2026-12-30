"""Audit simultaneous adjoints and reversal of one ordered pair."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "trace-window"))
from replay_window import WINDOW
from trace_audit import Audit, require, run

PROOFS = [HERE / ("RHJoint" + name + ".lean") for name in
          ("Parts", "Faces", "Line", "Even", "Sum", "Solution", "Return")]
GROUPS = ["joint_parts", "joint_operators", "joint_reversal", "joint_line",
          "joint_sum", "joint_solution", "joint_restart", "joint_return", "joint_model"]


def check_links(deps):
    require({"interval_parallelogram", "powers_difference", "norm_mul"} <= deps["joint_parts"],
            "Missing energy calculation")
    require("adjoint_pairing" in deps["joint_operators"], "Missing plane pairing")
    require({"hs_match_ambiguity", "hs_match_tables", "norm_mul"} <= deps["joint_reversal"],
            "Missing simultaneous comparison")
    require({"joint_reversal", "joint_exclude", "joint_skew_live", "joint_fixed", "joint_parts",
             "residual_line", "norm_zero"} <= deps["joint_line"], "Incomplete line proof")
    require({"joint_even", "joint_trace_live", "joint_sum_fixed", "hs_inverse_flip",
             "residual_square"} <= deps["joint_sum"], "Missing sum of the two observed cubes")
    require({"gap_parameter", "joint_line", "joint_operators", "joint_sum"} <= deps["joint_solution"],
            "Missing parameter construction")
    require({"hs_both_inputs", "unitrow_readback", "joint_solution"} <= deps["joint_restart"],
            "Missing return from either face")
    require({"polar_select", "joint_restart", "hs_member_rule"} <= deps["joint_return"],
            "Missing selection or recording")
    require({"joint_return", "zeta_model", "polar_recover", "hs_member_read"} <= deps["joint_model"],
            "Missing closed realization")
    require(not deps["joint_return"] & {"zeta_model", "AxisSection", "CountAt", "PrimeBand",
            "TraceDecay", "TraceApproach", "PathTrace", "PrimeEquation", "PowerApproximation"},
            "Unexpected dependence on a model, trace, prime or external counting")


JOINT = Audit("joint-reflection", "trace-window",
              "0012ebbb09496d4da94e5fee82912498b4cfaa3988bcaf332ebcde3a994e63fd",
              PROOFS, GROUPS, {"JointReadings"}, check_links, (*WINDOW.preceding, WINDOW),
              HERE / "Readback.lean.inc")


if __name__ == "__main__":
    run(JOINT)
