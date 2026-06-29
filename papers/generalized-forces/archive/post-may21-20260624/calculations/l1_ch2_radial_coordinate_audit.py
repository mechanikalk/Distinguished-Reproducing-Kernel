#!/usr/bin/env python3
"""Audit radial-coordinate compatibility for the Hqq shell handoff.

The quark `L_1` evaluator uses the geodesic polar variable `rho_L1`, visible in

    W_rad(rho_L1) = sinh(rho_L1)^3 cosh(rho_L1)
    R'' + (3 coth rho_L1 + tanh rho_L1) R' - ...

The exact CH2 shell source uses geodesic radius `R` and ball radius

    rho_ball = tanh(a R).

This audit records the compatibility condition.  The shell-source radius can be
fed to the `L_1` evaluator without reparametrization only when `rho_L1 = R` on
the accepted normalization.  The ball radius remains a separate variable.
"""

from __future__ import annotations

import argparse
import json
import math
from typing import Any


def audit(a_scale: float, l1_geodesic_scale: float, tolerance: float) -> dict[str, Any]:
    if a_scale <= 0.0:
        raise ValueError("a must be positive")
    if l1_geodesic_scale <= 0.0:
        raise ValueError("l1-geodesic-scale must be positive")
    if tolerance < 0.0:
        raise ValueError("tolerance must be nonnegative")

    scale_mismatch = abs(a_scale - l1_geodesic_scale)
    compatible = scale_mismatch <= tolerance
    return {
        "artifact": "l1_ch2_radial_coordinate_audit",
        "l1_coordinate": "rho_L1",
        "l1_coordinate_role": "geodesic polar radius in the L1 Liouville problem",
        "l1_weight": "sinh(rho_L1)^3 cosh(rho_L1)",
        "l1_radial_derivative": "3 coth(rho_L1) + tanh(rho_L1)",
        "shell_source_geodesic_radius": "R",
        "shell_source_ball_radius": "rho_ball = tanh(a R)",
        "a": a_scale,
        "l1_geodesic_scale": l1_geodesic_scale,
        "scale_mismatch": scale_mismatch,
        "tolerance": tolerance,
        "radial_variable_gate": (
            "closed" if compatible else "normalization-open"
        ),
        "handoff_rule": (
            "use rho_L1 = R; never substitute rho_ball for rho_L1"
            if compatible
            else "reparametrize shell-source R before emitting evaluator cells"
        ),
        "observed_particle_inputs": False,
    }


def sample_map(a_scale: float, radii: list[float]) -> list[dict[str, float]]:
    rows: list[dict[str, float]] = []
    for radius in radii:
        if radius < 0.0:
            raise ValueError("sample radii must be nonnegative")
        rows.append(
            {
                "R": radius,
                "rho_L1_if_compatible": radius,
                "rho_ball": math.tanh(a_scale * radius),
            }
        )
    return rows


def print_text(result: dict[str, Any]) -> None:
    print("L1/CH2 radial-coordinate compatibility audit")
    print(f"gate={result['radial_variable_gate']}")
    print(f"a={result['a']:.10g}")
    print(f"l1_geodesic_scale={result['l1_geodesic_scale']:.10g}")
    print(f"scale_mismatch={result['scale_mismatch']:.10g}")
    print(result["handoff_rule"])


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Audit radial-coordinate compatibility for the Hqq shell handoff."
    )
    parser.add_argument("--a", type=float, default=1.0)
    parser.add_argument("--l1-geodesic-scale", type=float, default=1.0)
    parser.add_argument("--tolerance", type=float, default=0.0)
    parser.add_argument("--sample-radii", type=float, nargs="*", default=[])
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    result = audit(args.a, args.l1_geodesic_scale, args.tolerance)
    if args.sample_radii:
        result["sample_map"] = sample_map(args.a, args.sample_radii)

    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print_text(result)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
