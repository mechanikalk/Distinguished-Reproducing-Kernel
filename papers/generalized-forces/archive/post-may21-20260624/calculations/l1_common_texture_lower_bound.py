#!/usr/bin/env python3
"""Numerical screen for the bare common L1 charged-texture lower bound.

This script checks the shifted Liouville operator

    H_shift = -d^2/drho^2 + U_geom(rho) - 4

where

    U_geom - 4 =
      15/(4 sinh(rho)^2) - 3/(4 cosh(rho)^2)
      = (12 sinh(rho)^2 + 15)/(4 sinh(rho)^2 cosh(rho)^2).

The analytic lower-bound certificate is the proof object.  This script is only
a reproducible finite-box sanity screen: with Dirichlet endpoints on
(rho_min, rho_max), the lowest shifted eigenvalue should remain positive and
approach zero from above as rho_max grows.  A negative value would indicate a
bug in the formula, discretization, or threshold convention.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass

import numpy as np
from scipy.linalg import eigh_tridiagonal


@dataclass(frozen=True)
class ScreenResult:
    rho_max: float
    grid_size: int
    rho_min: float
    min_potential: float
    eigenvalues: np.ndarray


def u_shift(rho: np.ndarray) -> np.ndarray:
    """Return U_geom(rho) - 4 in the Liouville bare L1 texture block."""
    sinh = np.sinh(rho)
    cosh = np.cosh(rho)
    return 15.0 / (4.0 * sinh * sinh) - 3.0 / (4.0 * cosh * cosh)


def screen_box(rho_max: float, grid_size: int, rho_min: float, levels: int) -> ScreenResult:
    """Compute the first shifted finite-box eigenvalues."""
    if grid_size < 8:
        raise ValueError("grid_size must be at least 8")
    if not (0.0 < rho_min < rho_max):
        raise ValueError("need 0 < rho_min < rho_max")

    rho = np.linspace(rho_min, rho_max, grid_size + 2)[1:-1]
    h = (rho_max - rho_min) / (grid_size + 1)
    potential = u_shift(rho)

    diagonal = 2.0 / (h * h) + potential
    off_diagonal = np.full(grid_size - 1, -1.0 / (h * h))
    eigvals = eigh_tridiagonal(
        diagonal,
        off_diagonal,
        select="i",
        select_range=(0, levels - 1),
        check_finite=False,
    )[0]
    return ScreenResult(
        rho_max=rho_max,
        grid_size=grid_size,
        rho_min=rho_min,
        min_potential=float(np.min(potential)),
        eigenvalues=eigvals,
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Screen the shifted bare L1 texture operator on finite boxes."
    )
    parser.add_argument("--rho-min", type=float, default=1.0e-4)
    parser.add_argument("--rho-max", type=float, nargs="+", default=[12.0, 20.0, 32.0])
    parser.add_argument("--grid-size", type=int, default=1800)
    parser.add_argument("--levels", type=int, default=4)
    args = parser.parse_args()

    print("Bare L1 shifted operator screen")
    print("H_shift = -d^2 + U_geom - 4 with Dirichlet finite-box endpoints")
    print(f"rho_min={args.rho_min:g}, grid_size={args.grid_size}, levels={args.levels}")
    print()

    any_negative = False
    for rho_max in args.rho_max:
        result = screen_box(rho_max, args.grid_size, args.rho_min, args.levels)
        eig_str = ", ".join(f"{x:.10g}" for x in result.eigenvalues)
        print(
            f"rho_max={result.rho_max:g} "
            f"min(U_geom-4)={result.min_potential:.10g} "
            f"eig_shift=[{eig_str}]"
        )
        any_negative = any_negative or bool(np.any(result.eigenvalues < -1.0e-10))

    print()
    if any_negative:
        print("FAIL: a negative shifted finite-box eigenvalue was detected.")
        return 1
    print("PASS: shifted finite-box eigenvalues are nonnegative in this screen.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
