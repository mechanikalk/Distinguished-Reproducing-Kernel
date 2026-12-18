"""Replay the Hermitian kernel and the independent cut branch together."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "joint-reflection"))
from replay_joint import JOINT
from trace_audit import Audit, require, run

CUTS = [HERE.parent / "zeta-cuts" / ("RHCut" + name + ".lean") for name in
        ("Decode", "Term", "Bound", "Sum", "Unique", "Step", "Interval",
         "Nested", "Rational", "Precision", "Value", "UniqueValue", "Split")]
FILES = [HERE / ("RHJoined" + name + ".lean") for name in
         ("Adjoint", "Square", "Distance", "Reflection", "Rows", "Scalar", "Solution", "Record", "Return")]
GROUPS = ["joined_adjoint", "joined_distance", "joined_scalar", "joined_solution",
          "joined_cuts", "joined_readback", "joined_rules", "joined_return", "joined_model"]
DEFS = {"EvenCell", "HermitianReadings", "CutWeight", "CutSum", "CutInterval", "LocatedCut"}


def check_links(deps):
    require({"joined_faces", "joined_shift", "cube_adjoint", "ac_star_recip", "aq_star"}
            <= deps["joined_adjoint"], "Missing adjoint calculation")
    require(not deps["joined_adjoint"] & {"Critical", "joint_line", "Casimir", "NormAt"},
            "An unnecessary scalar constraint entered Hermitian symmetry")
    require({"joint_even", "joined_square", "joined_scale", "joined_length", "ro_diag"}
            <= deps["joined_distance"], "Missing reduction to squared distance")
    require({"joined_exact", "joined_distance", "joined_rows", "joined_parts", "joined_skew_norm",
             "powers_difference", "joint_operators", "norm_mul"} <= deps["joined_scalar"],
            "Missing product calculation")
    require({"joined_scalar", "joined_adjoint", "joined_unique"} <= deps["joined_solution"],
            "Missing simultaneous comparison")
    require({"joined_solution", "joined_restart", "polar_select", "hs_both_inputs",
             "hs_member_rule"} <= deps["joined_return"], "Missing recovery from either face")
    require(not deps["joined_return"] & {"joint_model", "WindowLe", "AxisSection", "PrimeBand",
            "joint_line", "joint_sum", "TraceApproach", "TraceDecay", "PathTrace", "PrimeEquation",
            "joined_cuts", "joined_readback", "CutWeight"}, "Unrelated branch in main proof")
    require({"cut_exists", "cut_dirichlet", "cut_unique_value", "cut_split_sum",
             "cut_precision", "cut_injective"} <= deps["joined_cuts"], "Cut argument missing")
    require(not deps["joined_cuts"] & {"joined_scalar", "EvenCell", "joint_line", "CountAt"},
            "Unexpected dependence of rational cuts")
    require({"joint_model", "hs_member_read"} <= deps["joined_readback"]
            and {"joined_readback", "hs_member_write"} <= deps["joined_rules"],
            "Missing internally proved rule")
    require({"joined_rules", "joined_cuts", "joined_return", "hs_member_read", "polar_recover"}
            <= deps["joined_model"], "Missing rule or branch from constructed realization")


JOINED = Audit("adjoint-kernel", "joint-reflection",
               "b6a886404338e9f81fdbb8fd5d9f932c264519dbb5792763eab48da986a4aef0",
               CUTS + FILES, GROUPS, DEFS, check_links, (*JOINT.preceding, JOINT),
               HERE / "Readback.lean.inc",
               model_modules=tuple(p.name for p in CUTS) + ("RHJoinedRecord.lean",),
               sibling_sources=("zeta-cuts",), pooled_reader="joined_readback")

if __name__ == "__main__":
    run(JOINED)
