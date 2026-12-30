"""Check the root-free interval criterion and the shared solution."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "zeta-axis"))
from replay_axis import AXIS
from trace_audit import Audit, require, run

PROOFS = [HERE / ("RHWindow" + name + ".lean") for name in
          ("Roots", "Forced", "Band", "Ends", "Floor", "Overlap", "Strict", "Sample", "Solution", "Return")]
GROUPS = ["window_forced", "window_all", "window_iff", "window_minimum", "window_overlap",
          "window_strict", "window_sample", "window_solution", "window_return", "window_model"]
DEFS = {"WindowLe", "WindowConclusions"}


def check_links(deps):
    require({"repeat_split", "root_discriminant", "powers_difference", "ro_proper"}
            <= deps["window_forced"], "Missing discriminant proof")
    require({"interval_roots", "window_forced", "window_shift", "residual_line"}
            <= deps["window_all"], "Missing root construction")
    require({"powers_on_line", "window_bounds", "window_all"}
            <= deps["window_iff"], "Missing band equivalence")
    require({"window_floor", "window_ends", "window_iff"}
            <= deps["window_minimum"], "Missing arithmetic bound")
    require({"prime_five", "first_atom", "gaussian_trace", "powers_real_bound", "window_minimum"}
            <= deps["window_overlap"], "No overlap proof")
    require({"powers_exclude", "radius_limit", "residual_approach"}
            <= deps["window_strict"], "Missing strict inequality")
    require({"powers_point", "residual_square", "powers_trace", "gap_approach"}
            <= deps["window_sample"], "Missing two-step trace")
    require({"window_sample", "window_strict", "window_overlap", "powers_family"}
            <= deps["window_solution"], "Missing solution conclusion")
    require({"window_solution", "zeta_return", "zeta_section", "polar_select", "hs_member_rule"}
            <= deps["window_return"], "Missing common input")
    require({"window_return", "radius_critical", "approach_witness", "approach_every"}
            <= deps["window_model"], "Missing model-level comparison")
    require(not deps["window_overlap"] & {"TraceDecay", "TraceApproach", "PathTrace", "CountAt"},
            "The interval proof should require no limits, path or external index")
    require(not deps["window_solution"] & {"AxisSection", "CountAt", "approach_witness"},
            "The trace argument should be independent of the series and the model")
    require(not deps["window_return"] & {"approach_witness", "approach_every"},
            "A model dependence entered the general theorem")


WINDOW = Audit("trace-window", "zeta-axis",
               "90efcc9deb856ea2aee6173e19480948eb40970e49507134966ba027d8c458b4",
               PROOFS, GROUPS, DEFS, check_links, (*AXIS.preceding, AXIS), HERE / "Readback.lean.inc")


if __name__ == "__main__":
    run(WINDOW)
