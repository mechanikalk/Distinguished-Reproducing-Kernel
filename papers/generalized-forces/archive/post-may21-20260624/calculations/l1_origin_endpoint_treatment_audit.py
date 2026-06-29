#!/usr/bin/env python3
"""Audit the origin endpoint policy for finite L1 evaluator cells.

The `L_1` Liouville evaluator lives on `rho > 0` and uses the shifted geometry

    U_geom - 4 = 15/(4 sinh(rho)^2) - 3/(4 cosh(rho)^2).

This expression has a positive singular core, so any finite cell evaluator must
record how an origin-touching source cell is represented.  The default policy
keeps the first source cell and truncates it to `[epsilon, rho_hi]`; this is a
finite evaluator convention, not a proof of the analytic core limit.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
from typing import Any

from ch2_radial_hqq_shell_threshold import evaluate_cells


def payload_hash(payload: dict[str, Any]) -> str:
    data = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()[:16]


def interval_from_row(row: dict[str, Any], key: str) -> list[float]:
    value = row.get(key)
    if not (
        isinstance(value, list)
        and len(value) == 2
        and all(isinstance(x, (int, float)) for x in value)
    ):
        raise ValueError(f"row {row.get('label', '<unknown>')} lacks {key} interval")
    lo, hi = float(value[0]), float(value[1])
    if not (math.isfinite(lo) and math.isfinite(hi)) or lo > hi:
        raise ValueError(f"invalid interval in {key}: {value}")
    return [lo, hi]


def u_geom_shift(rho: float) -> float:
    if rho <= 0.0:
        raise ValueError("rho must be positive")
    sinh = math.sinh(rho)
    cosh = math.cosh(rho)
    return 15.0 / (4.0 * sinh * sinh) - 3.0 / (4.0 * cosh * cosh)


def geometry_shift_interval(rho: list[float]) -> list[float]:
    lo, hi = rho
    if lo <= 0.0 or hi <= lo:
        raise ValueError("geometry intervals must satisfy 0 < rho_lo < rho_hi")
    # U_geom - 4 is strictly decreasing on rho > 0.
    return [u_geom_shift(hi), u_geom_shift(lo)]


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


def adjusted_origin_cell(
    row: dict[str, Any],
    rho_min_epsilon: float,
    drop_origin_cell: bool,
) -> dict[str, Any] | None:
    radius = interval_from_row(row, "radius")
    if radius[0] > 0.0:
        return None
    if drop_origin_cell:
        return {
            "label": row.get("label", ""),
            "source_radius": radius,
            "policy": "drop-origin-cell",
            "adjusted_radius": None,
            "geometry_shift": None,
            "adjustment_hash": payload_hash(
                {
                    "label": row.get("label", ""),
                    "source_radius": radius,
                    "policy": "drop-origin-cell",
                }
            ),
        }
    if rho_min_epsilon <= 0.0:
        raise ValueError("rho-min-epsilon must be positive unless --drop-origin-cell is set")
    if rho_min_epsilon >= radius[1]:
        raise ValueError("rho-min-epsilon must stay inside the first source cell")
    adjusted_radius = [rho_min_epsilon, radius[1]]
    payload = {
        "label": row.get("label", ""),
        "source_radius": radius,
        "policy": "truncate-origin-cell",
        "adjusted_radius": adjusted_radius,
    }
    return {
        **payload,
        "geometry_shift": geometry_shift_interval(adjusted_radius),
        "adjustment_hash": payload_hash(payload),
    }


def audit(source: dict[str, Any], args: argparse.Namespace) -> dict[str, Any]:
    rows = source_rows(source)
    origin_rows = [
        adjusted_origin_cell(row, args.rho_min_epsilon, args.drop_origin_cell)
        for row in rows
        if interval_from_row(row, "radius")[0] <= 0.0
    ]
    origin_rows = [row for row in origin_rows if row is not None]

    if not origin_rows:
        endpoint_gate = "closed-no-origin-touching-cell"
    else:
        endpoint_gate = "finite-endpoint-closed"

    finite_rows = [
        row
        for row in origin_rows
        if row["adjusted_radius"] is not None and row["geometry_shift"] is not None
    ]
    return {
        "artifact": "l1_origin_endpoint_treatment_audit",
        "source_artifact": source.get("artifact", "unknown"),
        "source_hash": payload_hash(source),
        "rho_min_epsilon": None if args.drop_origin_cell else args.rho_min_epsilon,
        "drop_origin_cell": args.drop_origin_cell,
        "origin_touching_cells_detected": len(origin_rows),
        "endpoint_gate": endpoint_gate,
        "regular_core_branch": "R(rho) ~ rho",
        "liouville_core_branch": "f(rho) ~ rho^(5/2)",
        "singular_branch_rejected": "R(rho) ~ rho^(-3)",
        "finite_evaluator_endpoint_closed": True,
        "analytic_core_limit_kept_separate": True,
        "observed_particle_inputs": False,
        "origin_rows": origin_rows,
        "first_finite_adjusted_cell": finite_rows[0] if finite_rows else None,
    }


def print_text(result: dict[str, Any]) -> None:
    print("L1 origin endpoint treatment audit")
    print(f"gate={result['endpoint_gate']}")
    print(f"source={result['source_artifact']} hash={result['source_hash']}")
    print(f"origin_touching_cells={result['origin_touching_cells_detected']}")
    if result["drop_origin_cell"]:
        print("policy=drop-origin-cell")
    else:
        print(f"policy=truncate-origin-cell rho_min_epsilon={result['rho_min_epsilon']:.10g}")
    print(f"regular_core_branch={result['regular_core_branch']}")
    print(f"liouville_core_branch={result['liouville_core_branch']}")
    if result["first_finite_adjusted_cell"] is not None:
        row = result["first_finite_adjusted_cell"]
        print(
            "first_adjusted_cell="
            f"{row['label']} rho={row['adjusted_radius']} "
            f"geometry_shift={row['geometry_shift']}"
        )
    print("analytic_core_limit=kept separate")
    print("observed_particle_inputs=false")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Audit finite endpoint treatment for L1 origin-touching cells."
    )
    parser.add_argument("--input", type=Path, help="CH2 shell-source JSON")
    parser.add_argument("--gamma", type=float, default=3.0)
    parser.add_argument("--a", type=float, default=1.0)
    parser.add_argument("--r-max", type=float, default=4.0)
    parser.add_argument("--cells", type=int, default=8)
    parser.add_argument("--rho-min-epsilon", type=float, default=0.001)
    parser.add_argument("--drop-origin-cell", action="store_true")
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
