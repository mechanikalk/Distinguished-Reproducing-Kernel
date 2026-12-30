"""Replay the rectangular label calculation and the signed dimension tests."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "adjoint-kernel"))
from replay_joined import JOINED
from trace_audit import Audit, require, run

FILES = [HERE / ("RHSphere" + name + ".lean") for name in
         ("Cell", "Balance", "Fixed", "Interlace", "Dimension", "Action", "Rank", "Solution", "Return")]
GROUPS = ["sphere_fixed", "sphere_diagonal", "sphere_injective", "sphere_interlace",
          "sphere_dimension", "sphere_action", "sphere_solution", "sphere_return", "sphere_model"]
DEFS = {"BranchCell", "PairReturn", "SphereReadings"}


def check_links(deps):
    require({"sphere_corner", "ro_proper", "roc_nonnegative", "count_move"} <= deps["sphere_fixed"],
            "Missing corner or its converse")
    require({"BandCell", "BandLabel", "BranchCell"} <= deps["sphere_diagonal"],
            "Missing comparison with square labels")
    require({"sphere_balance", "band_triple", "am_cancel"} <= deps["sphere_injective"],
            "Missing multiplicity calculation")
    require({"raq_medial", "az_rotate"} <= deps["sphere_interlace"], "Missing interlacing")
    require({"rax_degree", "rax_formula", "rd_terminal_iff"} <= deps["sphere_dimension"],
            "Missing predecessor test")
    require({"sphere_rank", "sphere_pair", "sphere_trace", "frame_separates", "frame_expansion",
             "turn_build", "turn_unique", "frame_square", "frame_skew", "frame_hamiltonian",
             "turn_exists"} <= deps["sphere_action"], "Incomplete action")
    require(set(GROUPS[:6]) | {"sphere_total"} <= deps["sphere_solution"], "Missing results")
    require({"joined_return", "polar_select", "sphere_solution", "hs_member_rule"} <= deps["sphere_return"],
            "Missing general proof")
    # polar_select already uses Nat in the proof of shear_cycle. Check
    # the new calculations separately from that inherited dependency.
    require("Nat" not in deps["sphere_solution"], "External index in the new calculations")
    require(not deps["sphere_return"] & {"joined_model", "sphere_model", "CutWeight", "joint_line",
            "joint_model", "cubic_dimension_iff", "volume_faces", "constructed_dimension"},
            "Unrelated premise in selection")
    require({"sphere_return", "joined_model", "joined_readback", "joined_rules",
             "hs_member_read", "polar_recover"} <= deps["sphere_model"], "Missing realization")


SPHERE = Audit("spherical", "adjoint-kernel",
               "5abcd42f4c80039cbf2f8ad224d3c392ab12cec30a9e3fd4755bead2589d28c2",
               FILES, GROUPS, DEFS, check_links, (*JOINED.preceding, JOINED),
               JOINED.readback, pooled_reader=JOINED.pooled_reader)

if __name__ == "__main__":
    run(SPHERE)
