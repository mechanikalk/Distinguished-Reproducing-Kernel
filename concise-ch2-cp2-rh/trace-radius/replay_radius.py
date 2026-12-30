"""Replay both radius inequalities and the critical midpoint example."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "trace-gap"))
from trace_audit import Audit, require, run
from replay_gap import GAP

PROOFS = [HERE / ("RHRadius" + name + ".lean") for name in
          ("Scale", "Flux", "Gain", "Reverse", "Columns", "Pair", "Cross", "Margin", "Bound",
           "Small", "Window", "Limit", "Critical", "Inequality", "Return")]
GROUPS = ["radius_scale", "radius_pair", "radius_inequality", "radius_limit", "radius_critical",
          "radius_midpoint", "radius_return", "radius_model"]
DEFS = {"RadiusScale", "RadiusFlux", "RadiusPair", "RadiusColumns"}


def check_links(deps):
    require({"radius_count", "radius_gain", "radius_backward", "radius_forward",
             "double_column", "gap_count", "unit_iff_norm"} <= deps["radius_pair"], "Missing path step")
    require({"polar_select", "radius_unique", "radius_scale", "radius_inequality", "radius_critical",
             "radius_midpoint", "residual_prime_root"} <= deps["radius_return"], "Incomplete result")
    require({"radius_pair", "radius_cancel", "radius_margin", "radius_bound"} <= deps["radius_inequality"],
            "Missing finite inequality")
    require({"radius_bound", "radius_window", "residual_distance"} <= deps["radius_limit"],
            "Missing measured perturbation")
    require(not ({"gap_limit", "gap_approach", "TraceApproach", "Critical", "residual_trace",
                  "residual_prime_root"} & deps["radius_limit"]), "Radius assumed a line or a root")
    require({"radius_limit", "gap_limit"} <= deps["radius_critical"], "Missing joint constraint")
    require("radius_return" in deps["radius_model"], "Disconnected example")


RADIUS = Audit("trace-radius", "trace-gap",
               "10ed2ace3585ed550c5abb84eef052cd246f14d3b2a80d0afd515ccc9af0b771",
               PROOFS, GROUPS, DEFS, check_links, (GAP,))


if __name__ == "__main__":
    run(RADIUS)
