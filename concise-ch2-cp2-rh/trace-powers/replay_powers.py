"""Replay the prime powers and read each theorem back at the closed model."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "trace-gap"))
sys.path.insert(0, str(HERE.parent / "trace-radius"))
from trace_audit import Audit, require, run
from replay_gap import GAP
from replay_radius import RADIUS

PROOFS = [HERE / ("RHPowers" + name + ".lean") for name in
          ("Step", "Path", "Trace", "Sign", "Lift", "Phase", "Contract", "Length", "Chart", "Point",
           "Zero", "Distance", "Net", "Boundary", "Precision", "Counts", "Solution", "Face", "Return")]
MODEL_MODULES = tuple("RHApproach" + s + ".lean" for s in ("Bound", "Axis", "Count", "All"))
PROOFS[-1:-1] = [HERE / s for s in MODEL_MODULES]
GROUPS = ["powers_repeat", "powers_phases", "powers_net", "powers_counts", "powers_exclude",
          "powers_edge", "powers_solution", "powers_face", "approach_cofinal", "approach_every", "powers_return", "powers_model"]
DEFS = {"PrimeBand", "DyadicPhase", "PowerApproximation", "PowerConclusions"}


def check_links(deps):
    require({"powers_columns", "residual_prime_edge", "interval_roots", "repeat_split",
             "powers_update", "powers_kernel"} <= deps["powers_repeat"], "Missing transfer argument")
    require({"powers_distance", "powers_contract", "powers_zero", "powers_trace", "powers_chart"}
            <= deps["powers_net"], "Missing measured construction")
    require({"powers_phases", "powers_net", "powers_accuracy", "powers_growth", "powers_tolerance"}
            <= deps["powers_counts"], "Missing count estimate")
    require({"powers_point", "powers_band", "powers_exclude", "radius_pair"}
            <= deps["powers_edge"], "Missing endpoint proof")
    require({"powers_counts", "powers_repeat", "powers_edge", "powers_on_line", "first_atom"}
            <= deps["powers_solution"], "Missing prime-power conclusion")
    require({"powers_solution", "hs_both_inputs", "axisread_level", "unitrow_readback",
             "polar_recover", "hs_member_rule"} <= deps["powers_face"], "Missing single-face recovery")
    require({"powers_face", "polar_select", "polar_recover", "hs_member_rule"}
            <= deps["powers_return"], "Missing recovery or selection")
    require(not ({"TraceApproach", "TraceDecay", "gap_limit", "radius_limit", "residual_prime_root",
                  "hs_separated_entry"} & deps["powers_return"]), "Unexpected limit or model dependency")
    require({"approach_bound", "approach_majorize", "rival_model", "bare_transfer", "square_iff",
             "sign_at", "bound"} <= deps["approach_cofinal"], "Missing field or count bridge")
    require({"gap_approach", "powers_counts"} <= deps["approach_every"], "Tolerance bridge missing")
    require({"powers_return", "approach_cofinal", "approach_witness", "approach_every",
             "hs_model_base", "hs_frame_support", "hs_constructed_closure"} <= deps["powers_model"],
            "Disconnected model")


POWERS = Audit("trace-powers", "trace-radius",
               "631a6bbd71cac083e8fa4a44e6ba84aa9f4b10ecadfaab18d47377a5875f21e0",
               PROOFS, GROUPS, DEFS, check_links, (GAP, RADIUS), HERE / "Readback.lean.inc", MODEL_MODULES)


if __name__ == "__main__":
    run(POWERS)
