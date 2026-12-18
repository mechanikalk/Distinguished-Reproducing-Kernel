"""Check direct proof references in addition to dependency closures."""
from replay_window import WINDOW
from routes_axis import run_routes

if __name__ == "__main__":
    run_routes(WINDOW, {
        "window_all": {"window_center", "window_forced", "interval_roots"},
        "window_iff": {"window_all", "window_bounds", "powers_on_line"},
        "window_overlap": {"prime_five", "first_atom", "gaussian_trace", "window_iff", "window_minimum"},
        "window_return": {"zeta_return", "window_solution"},
        "window_model": {"approach_witness", "window_return", "window_overlap",
                         "radius_critical", "approach_every", "gap_approach"}
    })
