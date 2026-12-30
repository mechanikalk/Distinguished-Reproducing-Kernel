"""Verify direct proof references in the replayed terms."""
from replay_joint import JOINT
from routes_axis import run_routes

if __name__ == "__main__":
    run_routes(JOINT, {
        "joint_parts": {"powers_difference", "interval_parallelogram", "norm_mul"},
        "joint_reversal": {"hs_match_ambiguity", "hs_match_tables", "norm_mul"},
        "joint_line": {"joint_reversal", "joint_exclude", "joint_skew_live", "joint_fixed",
                       "joint_parts", "norm_zero", "residual_line"},
        "joint_sum": {"joint_even", "joint_trace_live", "joint_sum_fixed", "hs_inverse_flip"},
        "joint_solution": {"joint_line", "joint_sum", "gap_parameter", "joint_operators", "joint_parts"},
        "joint_restart": {"joint_solution", "hs_both_inputs", "unitrow_readback"},
        "joint_return": {"joint_solution", "polar_select", "joint_restart", "hs_member_rule"},
        "joint_model": {"joint_return", "zeta_model", "polar_recover", "hs_member_read"}
    })
