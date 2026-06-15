#!/usr/bin/env python3
"""Audit scalar-prefactor normalization for the CH2 Hqq shell source.

The shell-source artifact records the dimensionless radial shape of the Hqq
Hessian.  To become coefficient-cell data, that shape needs a closure-owned
scalar prefactor.  In the M16 prototype the schematic factor was

    sigma_Hqq = 1/2 area_cell k_q psi^2 projection_normalization sign.

For canonical `L1.V.cell` rows the coefficient is a pointwise density: the
audit sets `area_cell=1` so the later radial form assembly does not
double-count the cell measure.  A cell-integrated route is available only when
explicitly requested and requires an area-cell row.
The projection-normalization factor is route-owned: the exact projected-form
identity route may set it to the canonical unit factor, while comparison
envelopes must carry their own normalization in the envelope widths.
The representative-amplitude factor is also route-owned: it may be the unit
factor only when the Hqq source-density representative is itself normalized.
Downstream Ritz/B-Gram normalization of eigenvectors is recorded as a blocked
route here because it does not normalize the earlier source density.
The configuration-stiffness factor is source-chart owned: it may be the unit
factor only when the selected second-variation chart has normalized the Hqq
slot as `H_qq = D_q D_q T_K`; otherwise it remains an owner-extraction
obligation.
This audit records the required rows and, when all pieces are explicitly
provided, computes the resulting interval.  It does not use observed particle
data and does not promote a shell source without the separate projection route.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from ch2_radial_hqq_shell_threshold import evaluate_cells


@dataclass(frozen=True)
class Interval:
    lo: float
    hi: float

    def __post_init__(self) -> None:
        if not (math.isfinite(self.lo) and math.isfinite(self.hi)):
            raise ValueError(f"non-finite interval endpoint: {self}")
        if self.lo > self.hi:
            raise ValueError(f"invalid interval with lo > hi: {self}")

    @classmethod
    def point(cls, value: float) -> "Interval":
        return cls(float(value), float(value))

    def __mul__(self, other: "Interval") -> "Interval":
        products = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Interval(min(products), max(products))

    def scale(self, factor: float) -> "Interval":
        if factor >= 0.0:
            return Interval(factor * self.lo, factor * self.hi)
        return Interval(factor * self.hi, factor * self.lo)

    def sign_status(self) -> str:
        if self.lo == 0.0 and self.hi == 0.0:
            return "zero"
        if self.lo >= 0.0:
            return "nonnegative"
        if self.hi <= 0.0:
            return "nonpositive"
        return "mixed"

    def to_json(self) -> list[float]:
        return [self.lo, self.hi]


def parse_interval(value: str | None, name: str) -> Interval | None:
    if value is None:
        return None
    text = value.strip()
    if ":" in text:
        left, right = text.split(":", 1)
        return Interval(float(left), float(right))
    return Interval.point(float(text))


def payload_hash(payload: dict[str, Any]) -> str:
    data = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()[:16]


def load_or_generate_source(args: argparse.Namespace) -> dict[str, Any]:
    if args.input is not None:
        data = json.loads(args.input.read_text())
        if not isinstance(data, dict):
            raise ValueError("source JSON must be an object")
        return data
    return evaluate_cells(args.gamma, args.a, args.r_max, args.cells)


def source_rows(source: dict[str, Any]) -> list[dict[str, Any]]:
    rows = source.get("rows")
    if not isinstance(rows, list) or not rows:
        raise ValueError("source artifact must contain nonempty rows")
    if not all(isinstance(row, dict) for row in rows):
        raise ValueError("each source row must be an object")
    return rows


def orientation_sign(value: str) -> float:
    if value == "plus":
        return 1.0
    if value == "minus":
        return -1.0
    raise ValueError("orientation sign must be plus or minus")


def projection_normalization(args: argparse.Namespace) -> tuple[Interval | None, str]:
    explicit = parse_interval(args.projection_normalization, "projection-normalization")
    if explicit is not None:
        if args.projection_normalization_route != "open":
            raise ValueError(
                "use either --projection-normalization or "
                "--projection-normalization-route, not both"
            )
        return explicit, "explicit-interval"
    if args.projection_normalization_route == "projected-form-identity":
        return Interval.point(1.0), "route-owned-unit"
    if args.projection_normalization_route == "comparison-envelope":
        return None, "envelope-owned-open"
    return None, "open"


def psi_squared_normalization(args: argparse.Namespace) -> tuple[Interval | None, str]:
    explicit = parse_interval(args.psi_squared, "psi-squared")
    if explicit is not None:
        if args.psi_squared_route != "open":
            raise ValueError("use either --psi-squared or --psi-squared-route, not both")
        return explicit, "explicit-interval"
    if args.psi_squared_route == "source-density-normalized":
        return Interval.point(1.0), "route-owned-source-density-unit"
    if args.psi_squared_route == "downstream-b-gram":
        return None, "downstream-b-gram-does-not-close-source-density"
    return None, "open"


def configuration_stiffness(args: argparse.Namespace) -> tuple[Interval | None, str]:
    explicit = parse_interval(args.k_q, "k-q")
    if explicit is not None:
        if args.k_q_route != "open":
            raise ValueError("use either --k-q or --k-q-route, not both")
        return explicit, "explicit-interval"
    if args.k_q_route == "second-variation-normalized":
        return Interval.point(1.0), "route-owned-second-variation-unit"
    if args.k_q_route == "owner-extraction-pending":
        return None, "owner-extraction-pending"
    return None, "open"


def audit(source: dict[str, Any], args: argparse.Namespace) -> dict[str, Any]:
    rows = source_rows(source)
    if args.coefficient_mode == "pointwise-density":
        area_cell = Interval.point(1.0)
    elif args.coefficient_mode == "cell-integrated":
        area_cell = parse_interval(args.area_cell, "area-cell")
    else:
        area_cell = None
    projection_norm, projection_norm_status = projection_normalization(args)
    psi_squared, psi_squared_status = psi_squared_normalization(args)
    k_q, k_q_status = configuration_stiffness(args)

    factors = {
        "area_cell": area_cell,
        "k_q": k_q,
        "psi_squared": psi_squared,
        "projection_normalization": projection_norm,
    }
    if args.coefficient_mode == "open":
        open_items = ["coefficient_mode"]
    else:
        open_items = [
            name
            for name, value in factors.items()
            if value is None
        ]
    for name in ("k_q", "psi_squared", "projection_normalization"):
        if factors[name] is None and name not in open_items:
            open_items.append(name)
    if args.sign_orientation == "open":
        open_items.append("sign_orientation")

    prefactor: Interval | None = None
    if not open_items:
        product = Interval.point(0.5)
        for value in factors.values():
            assert value is not None
            product = product * value
        prefactor = product.scale(orientation_sign(args.sign_orientation))

    if prefactor is None:
        gate = "prefactor-open"
        promotion_status = "blocked: scalar prefactor is not closure-owned yet"
    else:
        gate = "prefactor-normalization-closed"
        promotion_status = (
            "prefactor closed only: projection route and spectral witnesses still required"
        )

    shell_crossing_cells = [
        row.get("label", "")
        for row in rows
        if bool(row.get("contains_shell", False))
    ]
    return {
        "artifact": "hqq_scalar_prefactor_normalization_audit",
        "source_artifact": source.get("artifact", "unknown"),
        "source_hash": payload_hash(source),
        "shell_crossing_cells": shell_crossing_cells,
        "factor_intervals": {
            name: None if value is None else value.to_json()
            for name, value in factors.items()
        },
        "coefficient_mode": args.coefficient_mode,
        "k_q_route": args.k_q_route,
        "k_q_status": k_q_status,
        "psi_squared_route": args.psi_squared_route,
        "psi_squared_status": psi_squared_status,
        "projection_normalization_route": args.projection_normalization_route,
        "projection_normalization_status": projection_norm_status,
        "double_count_guard": (
            "area_cell set to 1 for pointwise-density L1.V.cell rows"
            if args.coefficient_mode == "pointwise-density"
            else "cell-integrated route requires explicit area-cell row"
            if args.coefficient_mode == "cell-integrated"
            else "coefficient mode must be closed before prefactor promotion"
        ),
        "sign_orientation": args.sign_orientation,
        "prefactor_gate": gate,
        "prefactor_interval": None if prefactor is None else prefactor.to_json(),
        "prefactor_sign_status": None if prefactor is None else prefactor.sign_status(),
        "open_items": open_items,
        "promotion_status": promotion_status,
        "observed_particle_inputs": False,
    }


def print_text(result: dict[str, Any]) -> None:
    print("Hqq scalar-prefactor normalization audit")
    print(f"source={result['source_artifact']} hash={result['source_hash']}")
    print(f"gate={result['prefactor_gate']}")
    print(f"coefficient_mode={result['coefficient_mode']}")
    print(f"k_q={result['k_q_status']} route={result['k_q_route']}")
    print(
        "projection_normalization="
        f"{result['projection_normalization_status']} "
        f"route={result['projection_normalization_route']}"
    )
    print(
        f"psi_squared={result['psi_squared_status']} "
        f"route={result['psi_squared_route']}"
    )
    if result["prefactor_interval"] is not None:
        print(
            f"prefactor={result['prefactor_interval']} "
            f"sign={result['prefactor_sign_status']}"
        )
    if result["shell_crossing_cells"]:
        print("shell_crossing_cells=" + ", ".join(result["shell_crossing_cells"]))
    else:
        print("shell_crossing_cells=none")
    if result["open_items"]:
        print("open_items=" + ", ".join(result["open_items"]))
    else:
        print("open_items=none")
    print(result["promotion_status"])
    print("observed_particle_inputs=false")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Audit scalar-prefactor normalization for the Hqq shell source."
    )
    parser.add_argument("--input", type=Path, help="CH2 shell-source JSON")
    parser.add_argument("--gamma", type=float, default=3.0)
    parser.add_argument("--a", type=float, default=1.0)
    parser.add_argument("--r-max", type=float, default=4.0)
    parser.add_argument("--cells", type=int, default=8)
    parser.add_argument(
        "--coefficient-mode",
        choices=("open", "pointwise-density", "cell-integrated"),
        default="pointwise-density",
    )
    parser.add_argument("--area-cell")
    parser.add_argument("--k-q")
    parser.add_argument(
        "--k-q-route",
        choices=("open", "second-variation-normalized", "owner-extraction-pending"),
        default="open",
    )
    parser.add_argument("--psi-squared")
    parser.add_argument(
        "--psi-squared-route",
        choices=("open", "source-density-normalized", "downstream-b-gram"),
        default="open",
    )
    parser.add_argument("--projection-normalization")
    parser.add_argument(
        "--projection-normalization-route",
        choices=("open", "projected-form-identity", "comparison-envelope"),
        default="open",
    )
    parser.add_argument(
        "--sign-orientation",
        choices=("open", "plus", "minus"),
        default="open",
    )
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    source = load_or_generate_source(args)
    result = audit(source, args)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print_text(result)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
