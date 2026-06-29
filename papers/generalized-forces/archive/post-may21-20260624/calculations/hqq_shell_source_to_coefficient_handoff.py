#!/usr/bin/env python3
"""Handoff from the exact CH2 Hqq shell source to coefficient-cell inputs.

This artifact keeps the next quark step honest.  It can read or generate the
exact CH2 radial shell-source table and turn it into a coefficient-cell
handoff manifest.  By default it is source-only: it records the rows and the
open gates that prevent promotion to evaluator-ready `L1.V.cell` data.

Only with projection, radial-variable, prefactor, and finite endpoint gates
closed does it emit candidate JSON for `hqq_l1_binding_interval_evaluator.py`.
The default radial convention uses the audited canonical normalization
`rho_L1 = R` when the shell-source scale matches the `L_1` geodesic scale.
The default finite endpoint policy is the audited retained-cell convention
`[0,rho_hi] -> [0.001,rho_hi]`.

The canonical path consumes the projection-route audit and scalar-prefactor
audit artifacts, requiring matching source hashes.  If the selected route is a
comparison envelope, this artifact also requires a comparison-envelope cell
artifact; it passes those cells through to the evaluator instead of promoting
the shell-source radial rows to exact local cells.  The older direct flags are
retained only as plumbing fallbacks.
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


def scale_interval(values: list[float], scale: float) -> list[float]:
    return multiply_intervals(values, [scale, scale])


def multiply_intervals(left: list[float], right: list[float]) -> list[float]:
    products = [
        float(left[0]) * float(right[0]),
        float(left[0]) * float(right[1]),
        float(left[1]) * float(right[0]),
        float(left[1]) * float(right[1]),
    ]
    return [min(products), max(products)]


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


def load_artifact(path: Path | None, artifact_name: str) -> dict[str, Any] | None:
    if path is None:
        return None
    data = json.loads(path.read_text())
    if not isinstance(data, dict):
        raise ValueError(f"{artifact_name} JSON must be an object")
    if data.get("artifact") != artifact_name:
        raise ValueError(
            f"expected artifact={artifact_name}, got {data.get('artifact', '<missing>')}"
        )
    return data


def validate_artifact_source(
    artifact: dict[str, Any] | None,
    source_hash: str,
    artifact_name: str,
) -> None:
    if artifact is None:
        return
    if artifact.get("source_hash") != source_hash:
        raise ValueError(
            f"{artifact_name} source_hash mismatch: "
            f"{artifact.get('source_hash')} != {source_hash}"
        )
    if artifact.get("observed_particle_inputs") is not False:
        raise ValueError(f"{artifact_name} must record observed_particle_inputs=false")


def envelope_route_name(artifact: dict[str, Any]) -> str:
    route = artifact.get("route")
    if isinstance(route, str):
        return route
    metadata = artifact.get("metadata", {})
    if isinstance(metadata, dict) and isinstance(metadata.get("route"), str):
        return str(metadata["route"])
    return ""


def validate_comparison_envelope_cells(
    artifact: dict[str, Any] | None,
    source_hash: str,
) -> list[dict[str, Any]] | None:
    if artifact is None:
        return None
    validate_artifact_source(
        artifact, source_hash, "hqq_comparison_envelope_cell_intervals"
    )
    route = envelope_route_name(artifact)
    if "comparison-envelope" not in route:
        raise ValueError(
            "hqq_comparison_envelope_cell_intervals route must name "
            "comparison-envelope"
        )
    metadata = artifact.get("metadata", {})
    if isinstance(metadata, dict):
        observed_inputs = metadata.get("observed_particle_inputs", False)
        if observed_inputs not in (False, [], None):
            raise ValueError(
                "comparison-envelope metadata must record "
                "observed_particle_inputs=false"
            )
    cells = artifact.get("cells")
    if not isinstance(cells, list) or not cells:
        raise ValueError(
            "hqq_comparison_envelope_cell_intervals must contain nonempty cells"
        )
    if not all(isinstance(cell, dict) for cell in cells):
        raise ValueError("each comparison-envelope cell must be an object")
    for index, cell in enumerate(cells):
        label = str(cell.get("label", f"ENV.{index:03d}"))
        if "rho" not in cell and "rho_interval" not in cell:
            raise ValueError(f"{label}: comparison-envelope cell lacks rho")
        if "potential" not in cell and "a0" not in cell:
            raise ValueError(
                f"{label}: comparison-envelope cell needs potential or a0"
            )
    return cells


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


def adjusted_radius(
    row: dict[str, Any],
    rho_min_epsilon: float | None,
    drop_origin_cell: bool,
) -> list[float] | None:
    radius = interval_from_row(row, "radius")
    if radius[0] > 0.0:
        return radius
    if drop_origin_cell:
        return None
    if rho_min_epsilon is None or rho_min_epsilon <= 0.0:
        raise ValueError(
            "origin-touching cells require --rho-min-epsilon or --drop-origin-cell"
        )
    if rho_min_epsilon >= radius[1]:
        raise ValueError("--rho-min-epsilon must stay inside the first source cell")
    return [rho_min_epsilon, radius[1]]


def source_scale(source: dict[str, Any], args: argparse.Namespace) -> float:
    value = source.get("a", args.a)
    if not isinstance(value, (int, float)):
        raise ValueError("source scale a must be numeric")
    return float(value)


def radial_variable_gate_closed(source: dict[str, Any], args: argparse.Namespace) -> bool:
    if args.radial_variable_is_l1_rho:
        return True
    if args.l1_geodesic_scale <= 0.0:
        raise ValueError("--l1-geodesic-scale must be positive")
    if args.radial_tolerance < 0.0:
        raise ValueError("--radial-tolerance must be nonnegative")
    return abs(source_scale(source, args) - args.l1_geodesic_scale) <= args.radial_tolerance


def handoff_context(source: dict[str, Any], args: argparse.Namespace) -> dict[str, Any]:
    source_hash = payload_hash(source)
    projection_audit = load_artifact(
        args.projection_route_audit, "hqq_shell_projection_route_audit"
    )
    prefactor_audit = load_artifact(
        args.scalar_prefactor_audit, "hqq_scalar_prefactor_normalization_audit"
    )
    validate_artifact_source(
        projection_audit, source_hash, "hqq_shell_projection_route_audit"
    )
    validate_artifact_source(
        prefactor_audit, source_hash, "hqq_scalar_prefactor_normalization_audit"
    )
    comparison_envelope_artifact = load_artifact(
        args.comparison_envelope_cells, "hqq_comparison_envelope_cell_intervals"
    )
    comparison_envelope_cells = validate_comparison_envelope_cells(
        comparison_envelope_artifact, source_hash
    )

    projection_route = "legacy-local-projection" if args.certified_local_projection else "none"
    projection_gate = "legacy-flag" if args.certified_local_projection else "open"
    coefficient_dependency_status = "not-recorded"
    prefactor_route_hints: dict[str, str] = {}
    if projection_audit is not None:
        projection_route = str(projection_audit.get("accepted_route", "none"))
        projection_gate = str(projection_audit.get("projection_route_gate", "open"))
        coefficient_dependency_status = str(
            projection_audit.get("coefficient_handoff_status", "dependency-open")
        )
        hints = projection_audit.get("prefactor_route_hints", {})
        if isinstance(hints, dict):
            prefactor_route_hints = {str(k): str(v) for k, v in hints.items()}

    prefactor_interval: list[float] | None = None
    prefactor_gate = "open"
    if prefactor_audit is not None:
        prefactor_gate = str(prefactor_audit.get("prefactor_gate", "open"))
        interval = prefactor_audit.get("prefactor_interval")
        if (
            prefactor_gate == "prefactor-normalization-closed"
            and isinstance(interval, list)
            and len(interval) == 2
            and all(isinstance(x, (int, float)) for x in interval)
        ):
            prefactor_interval = [float(interval[0]), float(interval[1])]
    elif args.projection_scale is not None:
        prefactor_gate = "legacy-scale"
        prefactor_interval = [args.projection_scale, args.projection_scale]

    route_closed = projection_route in (
        "exact-local-projection",
        "comparison-envelope",
        "legacy-local-projection",
    ) and projection_gate in (
        "exact-local-projection-closed",
        "comparison-envelope-closed",
        "legacy-flag",
    )
    if (
        comparison_envelope_artifact is not None
        and projection_route != "comparison-envelope"
    ):
        raise ValueError(
            "--comparison-envelope-cells can only be used when the selected "
            "projection route is comparison-envelope"
        )
    return {
        "source_hash": source_hash,
        "projection_route": projection_route,
        "projection_gate": projection_gate,
        "projection_route_closed": route_closed,
        "coefficient_dependency_status": coefficient_dependency_status,
        "prefactor_route_hints": prefactor_route_hints,
        "prefactor_gate": prefactor_gate,
        "prefactor_interval": prefactor_interval,
        "comparison_envelope_artifact": comparison_envelope_artifact,
        "comparison_envelope_cells": comparison_envelope_cells,
        "comparison_envelope_cell_count": (
            None if comparison_envelope_cells is None else len(comparison_envelope_cells)
        ),
        "comparison_envelope_cells_ready": comparison_envelope_cells is not None,
    }


def open_gates(
    source: dict[str, Any],
    args: argparse.Namespace,
    context: dict[str, Any],
) -> list[str]:
    gates: list[str] = []
    if not radial_variable_gate_closed(source, args):
        gates.append("radial_variable_compatibility")
    if not bool(context["projection_route_closed"]):
        gates.append("local_projection_or_envelope_route")
    if (
        context["projection_route"] == "comparison-envelope"
        and not bool(context["comparison_envelope_cells_ready"])
    ):
        gates.append("comparison_envelope_cell_intervals")
    if context["prefactor_interval"] is None:
        gates.append("scalar_prefactor_normalization")
    if (
        not args.drop_origin_cell
        and (args.rho_min_epsilon is None or args.rho_min_epsilon <= 0.0)
    ):
        gates.append("origin_endpoint_treatment")
    return gates


def build_handoff_manifest(source: dict[str, Any], args: argparse.Namespace) -> dict[str, Any]:
    rows = source_rows(source)
    context = handoff_context(source, args)
    scale = context["prefactor_interval"]
    gates = open_gates(source, args, context)
    template_rows: list[dict[str, Any]] = []
    using_envelope_cells = (
        context["projection_route"] == "comparison-envelope"
        and bool(context["comparison_envelope_cells_ready"])
    )
    for row in rows:
        radial_eigenvalue = interval_from_row(row, "radial_eigenvalue")
        template_rows.append(
            {
                "label": row.get("label", ""),
                "radius": interval_from_row(row, "radius"),
                "source_sign_status": row.get("sign_status", "unknown"),
                "contains_shell": bool(row.get("contains_shell", False)),
                "candidate_a0_interval": (
                    None
                    if scale is None or using_envelope_cells
                    else multiply_intervals(radial_eigenvalue, scale)
                ),
                "candidate_a2_interval": [0.0, 0.0],
                "candidate_weighted_a1_derivative_over_weight": [0.0, 0.0],
                "route": (
                    "blocked-source-only"
                    if gates
                    else (
                        "source-template-only-envelope-cells-supplied"
                        if using_envelope_cells
                        else f"candidate-{context['projection_route']}"
                    )
                ),
            }
        )

    return {
        "artifact": "hqq_shell_source_to_coefficient_handoff",
        "source_artifact": source.get("artifact", "unknown"),
        "source_hash": context["source_hash"],
        "gamma": source.get("gamma"),
        "a": source.get("a"),
        "shell_radius": source.get("shell_radius"),
        "shell_tanh_squared": source.get("shell_tanh_squared"),
        "projection_scale": args.projection_scale,
        "scalar_prefactor_interval": scale,
        "projection_route": context["projection_route"],
        "projection_route_gate": context["projection_gate"],
        "coefficient_dependency_status": context["coefficient_dependency_status"],
        "prefactor_route_hints": context["prefactor_route_hints"],
        "scalar_prefactor_gate": context["prefactor_gate"],
        "comparison_envelope_cells_supplied": context["comparison_envelope_cells_ready"],
        "comparison_envelope_cell_count": context["comparison_envelope_cell_count"],
        "comparison_envelope_artifact_hash": (
            None
            if context["comparison_envelope_artifact"] is None
            else payload_hash(context["comparison_envelope_artifact"])
        ),
        "l1_geodesic_scale": args.l1_geodesic_scale,
        "radial_tolerance": args.radial_tolerance,
        "radial_variable_gate": (
            "closed" if radial_variable_gate_closed(source, args) else "normalization-open"
        ),
        "radial_handoff_rule": (
            "use rho_L1 = R; never substitute rho_ball for rho_L1"
            if radial_variable_gate_closed(source, args)
            else "reparametrize shell-source R before emitting evaluator cells"
        ),
        "rho_min_epsilon": args.rho_min_epsilon,
        "drop_origin_cell": args.drop_origin_cell,
        "endpoint_treatment": (
            "drop-origin-cell"
            if args.drop_origin_cell
            else "truncate-origin-cell"
        ),
        "open_gates": gates,
        "handoff_status": "source-only" if gates else "candidate-evaluator-ready",
        "promotion_status": (
            "blocked: not a quark potential or spectrum proof"
            if gates
            else "candidate only: still requires interval evaluator and Ritz/no-fourth proof"
        ),
        "observed_particle_inputs": False,
        "template_rows": template_rows,
    }


def evaluator_input(source: dict[str, Any], args: argparse.Namespace) -> dict[str, Any]:
    context = handoff_context(source, args)
    gates = open_gates(source, args, context)
    if gates:
        raise ValueError(
            "cannot emit evaluator input while gates are open: " + ", ".join(gates)
        )
    scale = context["prefactor_interval"]
    if scale is None:
        raise ValueError("a scalar prefactor interval is required")
    if context["projection_route"] == "comparison-envelope":
        cells = context["comparison_envelope_cells"]
        if cells is None:
            raise ValueError(
                "comparison-envelope routes require envelope cell intervals; "
                "the shell source cannot be emitted as exact local cells"
            )
        return {
            "metadata": {
                "route": "candidate-comparison-envelope",
                "observed_particle_inputs": False,
                "source_artifact": source.get("artifact", "unknown"),
                "source_hash": context["source_hash"],
                "scalar_prefactor_interval": scale,
                "comparison_envelope_artifact_hash": payload_hash(
                    context["comparison_envelope_artifact"]
                ),
                "projection_route_gate": context["projection_gate"],
                "scalar_prefactor_gate": context["prefactor_gate"],
                "radial_variable_gate": (
                    "closed"
                    if radial_variable_gate_closed(source, args)
                    else "normalization-open"
                ),
                "promotion_status": (
                    "candidate only: comparison-envelope cells are evaluator "
                    "input, not a quark spectrum proof"
                ),
            },
            "cells": cells,
        }

    cells: list[dict[str, Any]] = []
    for row in source_rows(source):
        rho = adjusted_radius(row, args.rho_min_epsilon, args.drop_origin_cell)
        if rho is None:
            continue
        a0 = multiply_intervals(interval_from_row(row, "radial_eigenvalue"), scale)
        cells.append(
            {
                "label": f"HC.{row.get('label', len(cells))}",
                "rho": rho,
                "a2": [0.0, 0.0],
                "a0": a0,
                "weighted_a1_derivative_over_weight": [0.0, 0.0],
                "route": f"candidate-{context['projection_route']}",
                "source_hash": payload_hash(row),
            }
        )

    if not cells:
        raise ValueError("no evaluator cells remain after endpoint treatment")

    return {
        "metadata": {
            "route": f"candidate-{context['projection_route']}",
            "observed_particle_inputs": False,
            "source_artifact": source.get("artifact", "unknown"),
            "source_hash": context["source_hash"],
            "scalar_prefactor_interval": scale,
            "projection_route_gate": context["projection_gate"],
            "scalar_prefactor_gate": context["prefactor_gate"],
            "radial_variable_gate": (
                "closed" if radial_variable_gate_closed(source, args) else "normalization-open"
            ),
            "promotion_status": (
                "candidate only: evaluator output is not a quark spectrum proof"
            ),
        },
        "cells": cells,
    }


def print_text(manifest: dict[str, Any]) -> None:
    print("Hqq shell-source to coefficient-cell handoff")
    print(f"source={manifest['source_artifact']} hash={manifest['source_hash']}")
    print(f"status={manifest['handoff_status']}")
    print(f"projection_scale={manifest['projection_scale']}")
    print(f"scalar_prefactor_interval={manifest['scalar_prefactor_interval']}")
    print(f"projection_route={manifest['projection_route']}")
    print(f"projection_route_gate={manifest['projection_route_gate']}")
    print(f"scalar_prefactor_gate={manifest['scalar_prefactor_gate']}")
    print(
        "comparison_envelope_cells="
        + (
            str(manifest["comparison_envelope_cell_count"])
            if manifest["comparison_envelope_cells_supplied"]
            else "not-supplied"
        )
    )
    print(f"radial_variable_gate={manifest['radial_variable_gate']}")
    print(f"shell_tanh_squared={manifest['shell_tanh_squared']}")
    if manifest["open_gates"]:
        print("open_gates=" + ", ".join(manifest["open_gates"]))
    else:
        print("open_gates=none")
    print()
    for row in manifest["template_rows"]:
        print(
            f"{row['label']} R={row['radius']} "
            f"shell={row['contains_shell']} "
            f"status={row['source_sign_status']} "
            f"a0={row['candidate_a0_interval']} route={row['route']}"
        )
    print()
    print(manifest["promotion_status"])


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Build the Hqq shell-source coefficient-cell handoff."
    )
    parser.add_argument("--input", type=Path, help="CH2 shell-source JSON")
    parser.add_argument("--gamma", type=float, default=3.0)
    parser.add_argument("--a", type=float, default=1.0)
    parser.add_argument("--r-max", type=float, default=4.0)
    parser.add_argument("--cells", type=int, default=8)
    parser.add_argument("--projection-scale", type=float)
    parser.add_argument("--projection-route-audit", type=Path)
    parser.add_argument("--scalar-prefactor-audit", type=Path)
    parser.add_argument(
        "--comparison-envelope-cells",
        type=Path,
        help="certified comparison-envelope interval-cell JSON",
    )
    parser.add_argument("--certified-local-projection", action="store_true")
    parser.add_argument("--radial-variable-is-l1-rho", action="store_true")
    parser.add_argument("--l1-geodesic-scale", type=float, default=1.0)
    parser.add_argument("--radial-tolerance", type=float, default=0.0)
    parser.add_argument("--rho-min-epsilon", type=float, default=0.001)
    parser.add_argument("--drop-origin-cell", action="store_true")
    parser.add_argument("--emit-evaluator-input", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    source = load_or_generate_source(args)
    if args.emit_evaluator_input:
        print(json.dumps(evaluator_input(source, args), indent=2, sort_keys=True))
        return 0

    manifest = build_handoff_manifest(source, args)
    if args.json:
        print(json.dumps(manifest, indent=2, sort_keys=True))
    else:
        print_text(manifest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
