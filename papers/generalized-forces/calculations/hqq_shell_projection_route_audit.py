#!/usr/bin/env python3
"""Audit the projection route for the CH2 Hqq shell source.

The exact shell-source rows give radial shape data, not a quark potential.
Before the rows can feed `L1.V.cell`, the handoff must choose one lawful route:

* exact local projection: the projected Hqq form is a local radial multiplier;
* comparison envelope: nonlocal/derivative/remainder pieces are bounded by
  ordered closure-owned envelopes;
* open/fiber-average-only: useful diagnostics, but not admissible promotion.

This artifact records that route decision without using observed particle data.
It also records the coefficient-handoff dependencies that the route can carry
downstream: source-chart normalization for `k_q`, source-density normalization
for `psi^2`, projection normalization, and sign-source compatibility.  These
dependencies do not turn a route into a spectrum proof.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any

from ch2_radial_hqq_shell_threshold import evaluate_cells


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


def route_inputs(args: argparse.Namespace) -> dict[str, bool]:
    return {
        "projected_form_identity": args.projected_form_identity,
        "off_radial_remainder_routed": args.off_radial_remainder_routed,
        "boundary_reclosure_routed": args.boundary_reclosure_routed,
        "nonlocal_remainder_routed": args.nonlocal_remainder_routed,
        "derivative_stiffness_routed": args.derivative_stiffness_routed,
        "carrier_interface_routed": args.carrier_interface_routed,
        "envelope_ordering_certified": args.envelope_ordering_certified,
        "envelope_width_finite": args.envelope_width_finite,
    }


def coefficient_dependency_inputs(args: argparse.Namespace) -> dict[str, bool]:
    return {
        "source_chart_normalized": args.source_chart_normalized,
        "source_density_normalized": args.source_density_normalized,
        "sign_source_compatible": args.sign_source_compatible,
    }


def missing_exact_items(inputs: dict[str, bool]) -> list[str]:
    required = (
        "projected_form_identity",
        "off_radial_remainder_routed",
        "boundary_reclosure_routed",
        "nonlocal_remainder_routed",
        "derivative_stiffness_routed",
        "carrier_interface_routed",
    )
    return [name for name in required if not inputs[name]]


def missing_envelope_items(inputs: dict[str, bool]) -> list[str]:
    required = (
        "off_radial_remainder_routed",
        "boundary_reclosure_routed",
        "nonlocal_remainder_routed",
        "derivative_stiffness_routed",
        "carrier_interface_routed",
        "envelope_ordering_certified",
        "envelope_width_finite",
    )
    return [name for name in required if not inputs[name]]


def prefactor_route_hints(
    accepted_route: str,
    inputs: dict[str, bool],
    dependency_inputs: dict[str, bool],
) -> dict[str, str]:
    if accepted_route == "exact-local-projection" and inputs["projected_form_identity"]:
        projection_route = "projected-form-identity"
    elif accepted_route == "comparison-envelope":
        projection_route = "comparison-envelope-width-owned"
    else:
        projection_route = "open"
    return {
        "k_q_route": (
            "second-variation-normalized"
            if dependency_inputs["source_chart_normalized"]
            else "owner-extraction-pending"
        ),
        "psi_squared_route": (
            "source-density-normalized"
            if dependency_inputs["source_density_normalized"]
            else "open"
        ),
        "projection_normalization_route": projection_route,
        "sign_orientation_route": (
            "sign-source-compatible"
            if dependency_inputs["sign_source_compatible"]
            else "open"
        ),
    }


def coefficient_dependency_open_items(
    accepted_route: str,
    dependency_inputs: dict[str, bool],
) -> list[str]:
    open_items: list[str] = []
    if accepted_route == "none":
        open_items.append("exact_or_envelope_projection_route")
    if not dependency_inputs["source_chart_normalized"]:
        open_items.append("source_chart_normalization_for_k_q")
    if not dependency_inputs["source_density_normalized"]:
        open_items.append("source_density_normalization_for_psi_squared")
    if not dependency_inputs["sign_source_compatible"]:
        open_items.append("sign_source_compatibility")
    return open_items


def audit(source: dict[str, Any], args: argparse.Namespace) -> dict[str, Any]:
    rows = source_rows(source)
    inputs = route_inputs(args)
    dependency_inputs = coefficient_dependency_inputs(args)
    shell_crossing_cells = [
        row.get("label", "")
        for row in rows
        if bool(row.get("contains_shell", False))
    ]

    exact_missing = missing_exact_items(inputs)
    envelope_missing = missing_envelope_items(inputs)
    if args.fiber_average_only:
        gate = "fiber-average-only"
        accepted_route = "none"
        open_items = sorted(set(envelope_missing + ["full_projected_form_identity"]))
        promotion_status = "blocked: fiber average cannot be used as exact local projection"
    elif args.certified_local_projection and not exact_missing:
        gate = "exact-local-projection-closed"
        accepted_route = "exact-local-projection"
        open_items = []
        promotion_status = (
            "route closed only: scalar prefactor and spectral witnesses still required"
        )
    elif args.certified_comparison_envelope and not envelope_missing:
        gate = "comparison-envelope-closed"
        accepted_route = "comparison-envelope"
        open_items = []
        promotion_status = (
            "route closed only: scalar prefactor and spectral witnesses still required"
        )
    else:
        gate = "projection-route-open"
        accepted_route = "none"
        open_items = sorted(set(exact_missing + envelope_missing))
        promotion_status = "blocked: shell source is not yet a local potential or envelope"

    dependency_open_items = coefficient_dependency_open_items(
        accepted_route, dependency_inputs
    )
    coefficient_handoff_status = (
        "ready-for-prefactor-plumbing"
        if accepted_route != "none" and not dependency_open_items
        else "dependency-open"
    )

    return {
        "artifact": "hqq_shell_projection_route_audit",
        "source_artifact": source.get("artifact", "unknown"),
        "source_hash": payload_hash(source),
        "shell_crossing_cells": shell_crossing_cells,
        "route_inputs": inputs,
        "coefficient_dependency_inputs": dependency_inputs,
        "certified_local_projection": args.certified_local_projection,
        "certified_comparison_envelope": args.certified_comparison_envelope,
        "fiber_average_only": args.fiber_average_only,
        "projection_route_gate": gate,
        "accepted_route": accepted_route,
        "open_items": open_items,
        "coefficient_dependency_open_items": dependency_open_items,
        "coefficient_handoff_status": coefficient_handoff_status,
        "prefactor_route_hints": prefactor_route_hints(
            accepted_route, inputs, dependency_inputs
        ),
        "promotion_status": promotion_status,
        "observed_particle_inputs": False,
    }


def print_text(result: dict[str, Any]) -> None:
    print("Hqq shell projection-route audit")
    print(f"source={result['source_artifact']} hash={result['source_hash']}")
    print(f"gate={result['projection_route_gate']}")
    print(f"accepted_route={result['accepted_route']}")
    if result["shell_crossing_cells"]:
        print("shell_crossing_cells=" + ", ".join(result["shell_crossing_cells"]))
    else:
        print("shell_crossing_cells=none")
    if result["open_items"]:
        print("open_items=" + ", ".join(result["open_items"]))
    else:
        print("open_items=none")
    if result["coefficient_dependency_open_items"]:
        print(
            "coefficient_dependency_open_items="
            + ", ".join(result["coefficient_dependency_open_items"])
        )
    else:
        print("coefficient_dependency_open_items=none")
    print(f"coefficient_handoff_status={result['coefficient_handoff_status']}")
    print(result["promotion_status"])
    print("observed_particle_inputs=false")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Audit the projection/envelope route for the Hqq shell source."
    )
    parser.add_argument("--input", type=Path, help="CH2 shell-source JSON")
    parser.add_argument("--gamma", type=float, default=3.0)
    parser.add_argument("--a", type=float, default=1.0)
    parser.add_argument("--r-max", type=float, default=4.0)
    parser.add_argument("--cells", type=int, default=8)
    parser.add_argument("--certified-local-projection", action="store_true")
    parser.add_argument("--certified-comparison-envelope", action="store_true")
    parser.add_argument("--fiber-average-only", action="store_true")
    parser.add_argument("--projected-form-identity", action="store_true")
    parser.add_argument("--off-radial-remainder-routed", action="store_true")
    parser.add_argument("--boundary-reclosure-routed", action="store_true")
    parser.add_argument("--nonlocal-remainder-routed", action="store_true")
    parser.add_argument("--derivative-stiffness-routed", action="store_true")
    parser.add_argument("--carrier-interface-routed", action="store_true")
    parser.add_argument("--envelope-ordering-certified", action="store_true")
    parser.add_argument("--envelope-width-finite", action="store_true")
    parser.add_argument("--source-chart-normalized", action="store_true")
    parser.add_argument("--source-density-normalized", action="store_true")
    parser.add_argument("--sign-source-compatible", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    if args.certified_local_projection and args.certified_comparison_envelope:
        raise ValueError("choose exact local projection or comparison envelope, not both")

    source = load_or_generate_source(args)
    result = audit(source, args)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print_text(result)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
