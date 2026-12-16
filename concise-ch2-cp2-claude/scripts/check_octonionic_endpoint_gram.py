#!/usr/bin/env python3
"""Exact Gram packets for the literal octonionic cubic endpoint.

The primary packet is the origin plus both signs of eight half-axis labels,
with real coefficients [-16, 1, ..., 1]. It retains the real part of the
FULL Fano coefficient kernel; it never substitutes scalar convolution of
real parts. Each ordered pair is computed directly and independently checked
against the diagonal/opposite/orthogonal rational formula.

Quaternionic and complex coordinate-subalgebra controls use the identical
kernel recipe. This is a reproducible rational certificate. The corresponding
Lean finite-obstruction module separately proves the Gram and arbitrary-
sampling-measure contradictions. Neither asserts a classification of all
possible octonionic reproductive kernels.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# The seven rows of the active OctonionicBoundaryObstruction.cross formula.
CROSS_PAIRS = (
    ((1, 3), (4, 5), (2, 6)),
    ((3, 0), (2, 4), (5, 6)),
    ((4, 1), (3, 5), (6, 0)),
    ((0, 1), (5, 2), (4, 6)),
    ((1, 2), (6, 3), (5, 0)),
    ((2, 3), (0, 4), (6, 1)),
    ((3, 4), (1, 5), (0, 2)),
)
ZERO = (Q(0),) * 8
ONE = (Q(1),) + (Q(0),) * 7
AXES = tuple(tuple(Q(i == j) for i in range(8)) for j in range(8))


def scale(c, x):
    return tuple(c * a for a in x)


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y))


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), Q(0))


def conjugate(x):
    return (x[0],) + tuple(-a for a in x[1:])


def multiply(x, y):
    u, v = x[1:], y[1:]
    cross = [sum((u[a] * v[b] - u[b] * v[a] for a, b in pairs), Q(0))
             for pairs in CROSS_PAIRS]
    return (x[0] * y[0] - dot(u, v),) + tuple(
        x[0] * v[i] + y[0] * u[i] + cross[i] for i in range(7))


def kernel(p, q):
    # Exactly conj(1-conj(q)*p) / normSq(1-conj(q)*p)^2.
    denominator = subtract(ONE, multiply(conjugate(q), p))
    norm = dot(denominator, denominator)
    return ZERO if norm == 0 else scale(1 / norm**2, conjugate(denominator))


def strings(vector):
    return [str(x) for x in vector]


def run():
    counts = {}

    def require(condition, category):
        if not condition:
            raise AssertionError(category)
        counts[category] = counts.get(category, 0) + 1

    # The H control is the actual Fano subalgebra span(1,e1,e2,e4).
    quaternion_indices = (0, 1, 2, 4)
    for i in quaternion_indices:
        for j in quaternion_indices:
            product = multiply(AXES[i], AXES[j])
            require(all(product[k] == 0 for k in range(8) if k not in quaternion_indices),
                    "quaternion_control_product_closure")
            for k in quaternion_indices:
                require(multiply(product, AXES[k]) == multiply(AXES[i], multiply(AXES[j], AXES[k])),
                        "quaternion_control_basis_associativity")
    for u in AXES:
        for v in AXES:
            require(multiply(conjugate(u), v)[0] == dot(u, v),
                    "real_binary_product_is_euclidean_pairing")

    def packet(name, indices, radius, expected):
        dimension = len(indices)
        labels = [ZERO] + [scale(sign * radius, AXES[i]) for i in indices for sign in (1, -1)]
        coefficients = [Q(-2 * dimension)] + [Q(1)] * (2 * dimension)
        square = radius**2
        values = [[kernel(p, q)[0] for q in labels] for p in labels]
        pair_counts = {name: 0 for name in ("origin", "diagonal", "opposite", "orthogonal")}
        for a, p in enumerate(labels):
            require(dot(p, p) < 1, "strictly_interior_probe")
            for b, q in enumerate(labels):
                require(kernel(q, p) == conjugate(kernel(p, q)), "full_kernel_hermitian_pair")
                if a == 0 or b == 0:
                    kind, formula = "origin", Q(1)
                elif a == b:
                    kind, formula = "diagonal", (1 - square)**-3
                elif p == scale(-1, q):
                    kind, formula = "opposite", (1 + square)**-3
                else:
                    kind, formula = "orthogonal", (1 + square**2)**-2
                require(values[a][b] == formula, "direct_fano_pair_vs_scalar_formula")
                pair_counts[kind] += 1
        require(sum(coefficients) == 0, "constant_cancellation")
        require(all(sum(coefficients[a] * labels[a][j] for a in range(len(labels))) == 0
                    for j in range(8)), "first_coordinate_cancellation")
        energy = sum((coefficients[a] * coefficients[b] * values[a][b]
                      for a in range(len(labels)) for b in range(len(labels))), Q(0))
        formula = (2 * dimension * ((1 - square)**-3 + (1 + square)**-3)
                   + 4 * dimension * (dimension - 1) / (1 + square**2)**2
                   - 4 * dimension**2)
        require(energy == formula == expected, "exact_energy_and_pair_count")
        require(energy < 0 if dimension == 8 else energy > 0, "obstruction_or_positive_control")
        return {
            "name": name, "real_axis_count": dimension, "radius": str(radius),
            "labels": [strings(p) for p in labels], "real_coefficients": strings(coefficients),
            "pair_counts": pair_counts, "pair_real_values": [[str(v) for v in row] for row in values],
            "energy": str(energy), "all_labels_strictly_inside": True,
        }

    packets = [
        packet("octonionic_17_point_obstruction", tuple(range(8)), Q(1, 2), Q(-11177728, 975375)),
        packet("quaternionic_9_point_positive_control", quaternion_indices, Q(1, 2), Q(1539136, 975375)),
        packet("complex_5_point_positive_control", (0, 1), Q(1, 2), Q(2551568, 975375)),
        packet("octonionic_smaller_radius_control", tuple(range(8)), Q(1, 4), Q(-1075931315968, 1095183237375)),
    ]
    sources = (
        "Drk/Papers/NoFreeParameters/OctonionicBoundaryObstruction.lean",
        "Drk/Papers/NoFreeParameters/OctonionicCubicEndpoint.lean",
        "Drk/Papers/NoFreeParameters/OctonionicCubicEndpointFiniteObstruction.lean",
    )
    return {
        "status": "all exact Fano, packet and control checks passed",
        "total_checks": sum(counts.values()), "counts": counts,
        "arithmetic": "Exact Fraction arithmetic; no floating point or numerical tolerances",
        "kernel": "conj(1-conj(q)*p) / normSq(1-conj(q)*p)^2, with explicit Fano binary products",
        "energy_formula": "2*d*((1-t^2)^(-3)+(1+t^2)^(-3))+4*d*(d-1)/(1+t^4)^2-4*d^2",
        "primary_ordered_pairs_verified": 289,
        "source_sha256": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in sources},
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "evidence_category": "Independent exact finite certificate; Lean proofs validated separately",
        "scope": "Specified literal endpoint only; no classification of all octonionic reproductive candidates",
        "packets": packets,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "checks/octonionic-endpoint-gram-diagnostics.json")
    parser.add_argument("--check", action="store_true", help="Compare the saved certificate instead of replacing it")
    args = parser.parse_args()
    result = run()
    if args.check:
        if json.loads(args.output.read_text()) != result:
            raise AssertionError("Saved endpoint Gram certificate differs; inspect before updating")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['total_checks']} exact checks; all 289 primary pairs verified; "
          "octonionic energy -11177728/975375, quaternionic and complex controls positive.")
    print(f"Report: {args.output}")


if __name__ == "__main__":
    main()
