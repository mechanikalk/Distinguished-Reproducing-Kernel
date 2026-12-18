"""Replay the normalized trace bound and measured limit with one guarded Lean worker."""
from pathlib import Path
from trace_audit import Audit, require, run

HERE = Path(__file__).resolve().parent
PROOFS = [HERE / ("RHGap" + name + ".lean") for name in
          ("Count", "Cone", "Step", "Columns", "Pair", "Weights", "Estimate", "Bound", "Small",
           "Radius", "Change", "Limit", "Sharp", "Return")]
GROUPS = ["gap_pair", "gap_bound", "gap_small", "gap_limit", "gap_approach", "gap_sharp",
          "gap_return", "gap_model"]
DEFS = {"WorkCone", "TraceDecay"}


def check_links(deps):
    require({"gap_bound", "gap_limit", "gap_approach", "gap_pair", "gap_sharp", "gap_exact",
             "gap_small", "polar_select", "residual_identity"} <= deps["gap_return"], "Missing theorem link")
    require({"area_step", "double_column", "residual_edge", "gap_backward", "gap_forward"}
            <= deps["gap_pair"], "Missing path energy supplier")
    require(not ({"TraceApproach", "residual_closed", "residual_trace", "gap_approach",
                  "residual_prime_root", "gap_exact"} & deps["gap_limit"]), "Used exact roots in limit")
    require("gap_bound" in deps["gap_limit"], "Missing quantitative bound")

GAP = Audit("trace-gap", "residual",
            "13997c36c0138508b560fb1a5aa5e5371a92923162e5c1989500ad695e629885",
            PROOFS, GROUPS, DEFS, check_links)


if __name__ == "__main__":
    run(GAP)
