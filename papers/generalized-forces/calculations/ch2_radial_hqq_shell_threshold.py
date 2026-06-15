#!/usr/bin/env python3
"""Compute the exact CH2 radial Hqq shell-threshold source table.

This artifact evaluates the radial source profile

    W_gamma(R) = sech(a R)^(2 gamma)

used in the H_qq shell/core crossover notes.  It reports the radial Hessian
sign split

    f''(R) / f(R) = p a^2 ((p + 1) tanh(a R)^2 - 1),  p = 2 gamma,

and the corresponding sign-switch

    tanh(a R_shell)^2 = 1 / (p + 1).

The rows are source rows for the Hqq coefficient-cell sheet.  They are not a
quark potential and are not positive evidence for a quark spectrum until the
normal-form coefficient packet, interval evaluator, and Ritz/no-fourth layers
consume them.
"""

from __future__ import annotations

import argparse
import json
import math
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class Interval:
    lo: float
    hi: float

    def __post_init__(self) -> None:
        if not (math.isfinite(self.lo) and math.isfinite(self.hi)):
            raise ValueError(f"non-finite interval endpoint: {self}")
        if self.lo > self.hi:
            raise ValueError(f"invalid interval with lo > hi: {self}")

    def to_json(self) -> list[float]:
        return [self.lo, self.hi]


@dataclass(frozen=True)
class ShellCell:
    label: str
    radius: Interval
    tanh_squared: Interval
    weight: Interval
    radial_factor: Interval
    radial_eigenvalue: Interval
    tangential_slope_factor: Interval
    sign_status: str
    contains_shell: bool

    def to_json(self) -> dict[str, Any]:
        return {
            "label": self.label,
            "radius": self.radius.to_json(),
            "tanh_squared": self.tanh_squared.to_json(),
            "weight": self.weight.to_json(),
            "radial_factor": self.radial_factor.to_json(),
            "radial_eigenvalue": self.radial_eigenvalue.to_json(),
            "tangential_slope_factor": self.tangential_slope_factor.to_json(),
            "sign_status": self.sign_status,
            "contains_shell": self.contains_shell,
        }


def tanh_squared(a_scale: float, radius: float) -> float:
    x = math.tanh(a_scale * radius)
    return x * x


def weight_from_y(y: float, p_power: float) -> float:
    return max(0.0, 1.0 - y) ** (0.5 * p_power)


def radial_factor_from_y(y: float, gamma: float, a_scale: float) -> float:
    p_power = 2.0 * gamma
    return p_power * a_scale * a_scale * ((p_power + 1.0) * y - 1.0)


def radial_eigenvalue_from_y(y: float, gamma: float, a_scale: float) -> float:
    p_power = 2.0 * gamma
    return weight_from_y(y, p_power) * radial_factor_from_y(y, gamma, a_scale)


def tangential_slope_factor(radius: float, gamma: float, a_scale: float) -> float:
    p_power = 2.0 * gamma
    return -p_power * a_scale * math.tanh(a_scale * radius)


def shell_radius(gamma: float, a_scale: float) -> float:
    p_power = 2.0 * gamma
    return math.atanh(1.0 / math.sqrt(p_power + 1.0)) / a_scale


def radial_eigenvalue_critical_y(gamma: float) -> float:
    p_power = 2.0 * gamma
    return (3.0 * p_power + 2.0) / ((p_power + 1.0) * (p_power + 2.0))


def sign_status(radial_factor: Interval) -> str:
    if radial_factor.hi < 0.0:
        return "core-contractive"
    if radial_factor.lo > 0.0:
        return "shell-radial-positive"
    if radial_factor.lo == 0.0 and radial_factor.hi == 0.0:
        return "shell-threshold"
    return "shell-crossing"


def evaluate_cell(
    index: int,
    left: float,
    right: float,
    gamma: float,
    a_scale: float,
) -> ShellCell:
    p_power = 2.0 * gamma
    y_left = tanh_squared(a_scale, left)
    y_right = tanh_squared(a_scale, right)
    y_shell = 1.0 / (p_power + 1.0)
    y_crit = radial_eigenvalue_critical_y(gamma)

    radial_factor = Interval(
        radial_factor_from_y(y_left, gamma, a_scale),
        radial_factor_from_y(y_right, gamma, a_scale),
    )
    weight = Interval(
        weight_from_y(y_right, p_power),
        weight_from_y(y_left, p_power),
    )

    eigen_samples = [
        radial_eigenvalue_from_y(y_left, gamma, a_scale),
        radial_eigenvalue_from_y(y_right, gamma, a_scale),
    ]
    if y_left <= y_crit <= y_right:
        eigen_samples.append(radial_eigenvalue_from_y(y_crit, gamma, a_scale))
    radial_eigenvalue = Interval(min(eigen_samples), max(eigen_samples))

    tangent_samples = [
        tangential_slope_factor(left, gamma, a_scale),
        tangential_slope_factor(right, gamma, a_scale),
    ]
    tangential = Interval(min(tangent_samples), max(tangent_samples))

    return ShellCell(
        label=f"C{index:03d}",
        radius=Interval(left, right),
        tanh_squared=Interval(y_left, y_right),
        weight=weight,
        radial_factor=radial_factor,
        radial_eigenvalue=radial_eigenvalue,
        tangential_slope_factor=tangential,
        sign_status=sign_status(radial_factor),
        contains_shell=y_left <= y_shell <= y_right,
    )


def evaluate_cells(
    gamma: float,
    a_scale: float,
    radius_max: float,
    cell_count: int,
) -> dict[str, Any]:
    if gamma <= 0.0:
        raise ValueError("gamma must be positive")
    if a_scale <= 0.0:
        raise ValueError("a must be positive")
    if radius_max <= 0.0:
        raise ValueError("R-max must be positive")
    if cell_count < 1:
        raise ValueError("cells must be positive")

    width = radius_max / cell_count
    cells = [
        evaluate_cell(i, i * width, (i + 1) * width, gamma, a_scale)
        for i in range(cell_count)
    ]
    p_power = 2.0 * gamma
    shell = shell_radius(gamma, a_scale)
    return {
        "artifact": "ch2_radial_hqq_shell_threshold",
        "gamma": gamma,
        "p": p_power,
        "a": a_scale,
        "radius_max": radius_max,
        "cell_count": cell_count,
        "shell_radius": shell,
        "shell_tanh_squared": 1.0 / (p_power + 1.0),
        "canonical_ch2_gamma3_shell_tanh_squared": 1.0 / 7.0,
        "rows": [cell.to_json() for cell in cells],
        "promotion_status": "source-only: not a quark potential or spectrum proof",
    }


def format_interval(values: list[float]) -> str:
    return f"[{values[0]:.10g}, {values[1]:.10g}]"


def print_text(result: dict[str, Any]) -> None:
    print("CH2 radial Hqq shell-threshold source table")
    print(f"gamma={result['gamma']:.10g}, p={result['p']:.10g}, a={result['a']:.10g}")
    print(f"R_shell={result['shell_radius']:.10g}")
    print(f"tanh(a R_shell)^2={result['shell_tanh_squared']:.10g}")
    print()
    for row in result["rows"]:
        print(
            f"{row['label']} R={format_interval(row['radius'])} "
            f"tanh2={format_interval(row['tanh_squared'])} "
            f"fpp/f={format_interval(row['radial_factor'])} "
            f"fpp={format_interval(row['radial_eigenvalue'])} "
            f"status={row['sign_status']} shell={row['contains_shell']}"
        )
    print()
    print("SOURCE ONLY: these rows may seed Hqq coefficient-cell work,")
    print("but they are not a quark potential or a spectrum proof.")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Compute CH2 radial Hqq shell-threshold source rows."
    )
    parser.add_argument("--gamma", type=float, default=3.0)
    parser.add_argument("--a", type=float, default=1.0)
    parser.add_argument("--r-max", type=float, default=4.0)
    parser.add_argument("--cells", type=int, default=8)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    result = evaluate_cells(args.gamma, args.a, args.r_max, args.cells)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print_text(result)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
