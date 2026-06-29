#!/usr/bin/env python3
"""Evaluate Hqq-owned L1.V.cell interval rows.

This is a small calculation artifact for the quark binding path:

    H_qq coefficient cells -> local/envelope potential intervals
    -> shifted L1 geometry intervals -> sign-split L1.V.cell rows.

It does not derive the H_qq coefficients.  It only freezes the finite interval
bookkeeping once those coefficients, or a certified comparison envelope, are
provided.  The built-in demo is a zero-Hqq control branch and must not be used
as positive quark binding evidence.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Any


REMAINDER_KEYS = (
    "remainder_envelope",
    "boundary_remainder",
    "nonlocal_remainder",
    "off_diagonal_remainder",
    "carrier_interface_remainder",
)


def coefficient_cell_schema() -> dict[str, Any]:
    interval = {
        "description": "Either a scalar point value, a [lo, hi] pair, or an object with lo/hi.",
        "oneOf": [
            {"type": "number"},
            {
                "type": "array",
                "minItems": 2,
                "maxItems": 2,
                "items": {"type": "number"},
            },
            {
                "type": "object",
                "required": ["lo", "hi"],
                "properties": {
                    "lo": {"type": "number"},
                    "hi": {"type": "number"},
                },
                "additionalProperties": False,
            },
        ],
    }
    cell_properties = {
        "label": {"type": "string"},
        "rho": interval,
        "rho_interval": interval,
        "route": {"type": "string"},
        "source_hash": {"type": "string"},
        "potential": interval,
        "a2": interval,
        "a0": interval,
        "weighted_a1_derivative_over_weight": interval,
        "a1": interval,
        "a1_prime": interval,
        "d_log_weight": interval,
    }
    for key in REMAINDER_KEYS:
        cell_properties[key] = interval

    return {
        "$schema": "https://json-schema.org/draft/2020-12/schema",
        "title": "Hqq L1.V.cell coefficient interval input",
        "type": "object",
        "required": ["metadata", "cells"],
        "properties": {
            "metadata": {
                "type": "object",
                "required": ["route", "observed_particle_inputs"],
                "properties": {
                    "route": {
                        "type": "string",
                        "description": "Accepted Hqq route, e.g. exact-local or comparison-envelope.",
                    },
                    "observed_particle_inputs": {
                        "const": False,
                        "description": "Must remain false; observed particle data are not valid inputs.",
                    },
                    "source_hash": {"type": "string"},
                    "branch": {"type": "string"},
                    "radial_weight": {"type": "string"},
                },
                "additionalProperties": True,
            },
            "cells": {
                "type": "array",
                "minItems": 1,
                "items": {
                    "type": "object",
                    "required": ["rho"],
                    "properties": cell_properties,
                    "additionalProperties": True,
                    "anyOf": [
                        {"required": ["potential"]},
                        {"required": ["a0"]},
                    ],
                },
            },
        },
        "additionalProperties": True,
    }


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

    def __add__(self, other: "Interval") -> "Interval":
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Interval") -> "Interval":
        return Interval(self.lo - other.hi, self.hi - other.lo)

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

    def is_zero(self) -> bool:
        return self.lo == 0.0 and self.hi == 0.0

    def positive_part(self) -> "Interval":
        if self.hi <= 0.0:
            return Interval.point(0.0)
        if self.lo >= 0.0:
            return Interval(self.lo, self.hi)
        return Interval(0.0, self.hi)

    def negative_part(self) -> "Interval":
        if self.lo >= 0.0:
            return Interval.point(0.0)
        if self.hi <= 0.0:
            return Interval(-self.hi, -self.lo)
        return Interval(0.0, -self.lo)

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


@dataclass(frozen=True)
class CellEvaluation:
    label: str
    rho: Interval
    geometry_shift: Interval
    potential: Interval
    total_shift: Interval
    positive_part: Interval
    negative_part: Interval
    sign_status: str
    negative_support: bool
    route: str
    formula: str
    source_hash: str

    def to_json(self) -> dict[str, Any]:
        return {
            "label": self.label,
            "rho": self.rho.to_json(),
            "geometry_shift": self.geometry_shift.to_json(),
            "potential": self.potential.to_json(),
            "total_shift": self.total_shift.to_json(),
            "positive_part": self.positive_part.to_json(),
            "negative_part": self.negative_part.to_json(),
            "sign_status": self.sign_status,
            "negative_support": self.negative_support,
            "route": self.route,
            "formula": self.formula,
            "source_hash": self.source_hash,
        }


def parse_interval(value: Any, name: str) -> Interval:
    if isinstance(value, (int, float)):
        return Interval.point(float(value))
    if isinstance(value, list) and len(value) == 2:
        return Interval(float(value[0]), float(value[1]))
    if isinstance(value, dict) and {"lo", "hi"} <= set(value):
        return Interval(float(value["lo"]), float(value["hi"]))
    raise ValueError(f"{name} must be a number, [lo, hi], or {{lo, hi}}")


def u_geom_shift(rho: float) -> float:
    sinh = math.sinh(rho)
    cosh = math.cosh(rho)
    return 15.0 / (4.0 * sinh * sinh) - 3.0 / (4.0 * cosh * cosh)


def geometry_shift_interval(rho: Interval) -> Interval:
    if rho.lo <= 0.0:
        raise ValueError("rho cells must stay inside rho > 0")
    # U_geom - 4 is strictly decreasing on rho > 0, so endpoint evaluation is
    # an interval enclosure for each radial cell.
    return Interval(u_geom_shift(rho.hi), u_geom_shift(rho.lo))


def cell_hash(cell: dict[str, Any]) -> str:
    payload = json.dumps(cell, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(payload).hexdigest()[:16]


def collect_remainders(cell: dict[str, Any]) -> Interval:
    total = Interval.point(0.0)
    for key in REMAINDER_KEYS:
        if key in cell:
            total = total + parse_interval(cell[key], key)
    return total


def local_potential_from_coefficients(cell: dict[str, Any]) -> tuple[Interval, str]:
    if "a0" not in cell:
        raise ValueError("coefficient route requires a0 or a direct potential interval")

    a0 = parse_interval(cell["a0"], "a0")
    if "weighted_a1_derivative_over_weight" in cell:
        weighted_derivative = parse_interval(
            cell["weighted_a1_derivative_over_weight"],
            "weighted_a1_derivative_over_weight",
        )
        formula = "a0 - 0.5 * (W a1)'/W"
    elif {"a1", "a1_prime", "d_log_weight"} <= set(cell):
        a1 = parse_interval(cell["a1"], "a1")
        a1_prime = parse_interval(cell["a1_prime"], "a1_prime")
        d_log_weight = parse_interval(cell["d_log_weight"], "d_log_weight")
        weighted_derivative = a1_prime + (a1 * d_log_weight)
        formula = "a0 - 0.5 * (a1' + a1 dlogW)"
    else:
        weighted_derivative = Interval.point(0.0)
        formula = "a0 with zero weighted-a1 derivative"

    if "a2" in cell:
        a2 = parse_interval(cell["a2"], "a2")
        if not a2.is_zero() and not any(key in cell for key in REMAINDER_KEYS):
            raise ValueError(
                "nonzero a2 requires an explicit remainder/comparison envelope"
            )

    return a0 - weighted_derivative.scale(0.5), formula


def potential_interval(cell: dict[str, Any]) -> tuple[Interval, str]:
    remainder = collect_remainders(cell)
    if "potential" in cell:
        potential = parse_interval(cell["potential"], "potential")
        return potential + remainder, "provided potential plus routed envelope"

    local_potential, formula = local_potential_from_coefficients(cell)
    return local_potential + remainder, formula


def evaluate_cell(cell: dict[str, Any], index: int, default_route: str) -> CellEvaluation:
    label = str(cell.get("label", f"I{index:03d}"))
    rho = parse_interval(cell.get("rho", cell.get("rho_interval")), f"{label}.rho")
    if rho.lo <= 0.0 or rho.lo >= rho.hi:
        raise ValueError(f"{label}: rho must satisfy 0 < lo < hi")

    geometry = geometry_shift_interval(rho)
    potential, formula = potential_interval(cell)
    total = geometry + potential
    negative = total.negative_part()

    return CellEvaluation(
        label=label,
        rho=rho,
        geometry_shift=geometry,
        potential=potential,
        total_shift=total,
        positive_part=total.positive_part(),
        negative_part=negative,
        sign_status=total.sign_status(),
        negative_support=negative.hi > 0.0,
        route=str(cell.get("route", default_route)),
        formula=formula,
        source_hash=str(cell.get("source_hash", cell_hash(cell))),
    )


def load_cells(path: Path) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    data = json.loads(path.read_text())
    if not isinstance(data, dict):
        raise ValueError("input JSON must be an object")
    cells = data.get("cells")
    if not isinstance(cells, list) or not cells:
        raise ValueError("input JSON must contain a nonempty cells array")
    if not all(isinstance(cell, dict) for cell in cells):
        raise ValueError("each cell must be an object")
    return data, cells


def demo_payload(rho_min: float, rho_max: float, cell_count: int) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    if cell_count < 1:
        raise ValueError("demo cell count must be positive")
    if not (0.0 < rho_min < rho_max):
        raise ValueError("need 0 < rho_min < rho_max for demo cells")

    width = (rho_max - rho_min) / cell_count
    cells: list[dict[str, Any]] = []
    for index in range(cell_count):
        left = rho_min + index * width
        right = rho_min + (index + 1) * width
        cells.append(
            {
                "label": f"Z{index:03d}",
                "rho": [left, right],
                "a0": [0.0, 0.0],
                "weighted_a1_derivative_over_weight": [0.0, 0.0],
                "a2": [0.0, 0.0],
                "route": "demo-zero-hqq-control",
            }
        )
    metadata = {
        "route": "demo-zero-hqq-control",
        "observed_particle_inputs": False,
    }
    return {"metadata": metadata, "cells": cells}, cells


def evaluate_payload(data: dict[str, Any], cells: list[dict[str, Any]]) -> dict[str, Any]:
    metadata = data.get("metadata", {})
    if not isinstance(metadata, dict):
        raise ValueError("metadata must be an object when present")
    observed_inputs = metadata.get("observed_particle_inputs", False)
    if observed_inputs not in (False, [], None):
        raise ValueError("observed particle inputs are not allowed in this evaluator")

    default_route = str(metadata.get("route", "hqq-local-or-envelope"))
    rows = [evaluate_cell(cell, index, default_route) for index, cell in enumerate(cells)]
    negative_count = sum(1 for row in rows if row.negative_support)
    payload_hash = hashlib.sha256(
        json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()

    return {
        "artifact": "hqq_l1_binding_interval_evaluator",
        "payload_hash": payload_hash,
        "route": default_route,
        "observed_particle_inputs": False,
        "cell_count": len(rows),
        "negative_support_cell_count": negative_count,
        "has_negative_support": negative_count > 0,
        "rows": [row.to_json() for row in rows],
    }


def format_interval(interval: list[float]) -> str:
    return f"[{interval[0]:.10g}, {interval[1]:.10g}]"


def print_text(result: dict[str, Any], demo_zero: bool) -> None:
    print("Hqq-owned L1.V.cell interval evaluator")
    print(f"route={result['route']}")
    print(f"payload_hash={result['payload_hash'][:16]}")
    print(f"cells={result['cell_count']}")
    print(f"negative_support_cells={result['negative_support_cell_count']}")
    print()

    for row in result["rows"]:
        print(
            f"{row['label']} rho={format_interval(row['rho'])} "
            f"geom={format_interval(row['geometry_shift'])} "
            f"V={format_interval(row['potential'])} "
            f"total={format_interval(row['total_shift'])} "
            f"sign={row['sign_status']} neg_support={row['negative_support']}"
        )

    print()
    if demo_zero:
        print(
            "CONTROL: zero-Hqq branch has no closure-owned negative well; "
            "it is not quark evidence."
        )
    elif result["has_negative_support"]:
        print(
            "CANDIDATE: negative support cells are present; this is input for "
            "Ritz/no-fourth witnesses, not a spectrum proof."
        )
    else:
        print("CONTROL/REJECTION: no negative support cells were detected.")
    print("PASS: interval rows evaluated without observed-particle inputs.")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Evaluate Hqq-owned L1.V.cell interval rows."
    )
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--input", type=Path, help="JSON file with Hqq cell intervals")
    source.add_argument(
        "--demo-zero-hqq",
        action="store_true",
        help="run the zero-Hqq control branch",
    )
    source.add_argument(
        "--schema",
        action="store_true",
        help="emit the coefficient-cell JSON input schema",
    )
    parser.add_argument("--rho-min", type=float, default=0.1)
    parser.add_argument("--rho-max", type=float, default=12.0)
    parser.add_argument("--cells", type=int, default=8)
    parser.add_argument("--json", action="store_true", help="emit JSON rows")
    args = parser.parse_args()

    if args.schema:
        print(json.dumps(coefficient_cell_schema(), indent=2, sort_keys=True))
        return 0

    if args.demo_zero_hqq:
        data, cells = demo_payload(args.rho_min, args.rho_max, args.cells)
    else:
        data, cells = load_cells(args.input)

    result = evaluate_payload(data, cells)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print_text(result, args.demo_zero_hqq)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
