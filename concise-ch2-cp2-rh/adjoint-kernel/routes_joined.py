"""Check direct proof references in the saved kernel terms."""
from replay_joined import JOINED
from routes_axis import run_routes

if __name__ == "__main__":
    run_routes(JOINED, {
        "joined_adjoint": {"joined_faces", "ap_star_add", "ac_star_recip"},
        "joined_distance": {"joined_square", "joined_length", "joined_scale"},
        "joined_exact": {"joined_rows", "joined_distance", "joined_move"},
        "joined_scalar": {"joined_parts", "joint_operators", "joined_exact", "joined_skew_norm"},
        "joined_solution": {"joined_adjoint", "joined_unique", "joined_scalar"},
        "joined_readback": {"hs_member_read", "joint_model"},
        "joined_rules": {"joined_readback", "hs_member_write", "hs_member_rule"},
        "joined_cuts": {"cut_unique_value", "cut_exists", "cut_split_sum", "cut_dirichlet"},
        "joined_return": {"joined_solution", "joined_restart", "polar_select"},
        "joined_model": {"joined_return", "joined_rules", "joined_cuts", "joint_model"}
    })
