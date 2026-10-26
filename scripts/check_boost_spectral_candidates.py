#!/usr/bin/env python3
"""Finite spectral diagnostics for boost-related Hamiltonian candidates.

Standard library only. Integer degeneracies and Jacobi path moments are exact.
Heat comparisons use floating point and are diagnostics, not operator-domain
proofs. No arithmetic completion or zero identification is introduced.
"""

import argparse
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Checks:
    def __init__(self):
        self.counts = {}

    def require(self, condition, category):
        if not condition:
            raise AssertionError(category)
        self.counts[category] = self.counts.get(category, 0) + 1


def vacuum_moments(p):
    # Monic recurrence x P_n=P_(n+1)+n(n+p-1)P_(n-1).
    # Returning paths give vacuum moments without any irrational square roots.
    coefficients = {0: 1}
    moments = []
    for step in range(1, 7):
        successor = {}
        for n, c in coefficients.items():
            successor[n + 1] = successor.get(n + 1, 0) + c
            if n:
                successor[n - 1] = successor.get(n - 1, 0) + c * n * (n + p - 1)
        coefficients = successor
        if step % 2 == 0:
            moments.append(coefficients.get(0, 0))
    return moments


def run():
    check = Checks()
    moments = []
    for p in range(2, 7):
        computed = vacuum_moments(p)
        expected = [p, p * (3 * p + 2), p * (15 * p * p + 30 * p + 16)]
        for actual, target in zip(computed, expected):
            check.require(actual == target, "exact_jacobi_moment")
        moments.append({"p": p, "moments_2_4_6": computed})

    degeneracies = []
    for k in range(3, 61):
        # Explicit count of degree labels, independent of the floor formula.
        count = sum(1 for j in range(k + 1) for ell in range(k + 1) if 2 * j + ell + 3 == k)
        check.require(count == (k - 1) // 2, "exact_compact_cartan_multiplicity")
        degeneracies.append({"energy": k, "multiplicity": count})
    for degree in range(61):
        count = sum(1 for j in range(degree + 1) for ell in range(degree + 1) if j + ell == degree)
        check.require(count == degree + 1, "exact_central_multiplicity")

    # CP2 O(3): the opposite signed section multiplier changes +3 to -3.
    compact_weights = [{"j": j, "ell": ell, "energy": 2 * j + ell - 3}
                       for j in range(4) for ell in range(4 - j)]
    spectrum = sorted(row["energy"] for row in compact_weights)
    check.require(len(compact_weights) == 10, "exact_compact_O3_dimension")
    check.require(sum(spectrum) == 0, "exact_compact_O3_trace")
    check.require(spectrum == sorted(-value for value in spectrum), "exact_compact_O3_reflection")
    for row in compact_weights:
        check.require((2 * row["j"] + row["ell"] + 3) - row["energy"] == 6,
                      "exact_signed_section_multiplier_offset")

    heat = []
    for t in (0.05, 0.2, 1.0, 2.0):
        direct = math.fsum(((k - 1) // 2) * math.exp(-k * t) for k in range(3, 4001))
        formula = math.exp(-3 * t) / ((1 - math.exp(-2 * t)) * (1 - math.exp(-t)))
        central = math.fsum((k + 1) * math.exp(-3 * (k + 2) * t) for k in range(2001))
        central_formula = math.exp(-6 * t) / (1 - math.exp(-3 * t)) ** 2
        axial = math.fsum(math.exp(-(2 * j + 3) * t) for j in range(2001))
        axial_formula = math.exp(-3 * t) / (1 - math.exp(-2 * t))
        for actual, target in ((direct, formula), (central, central_formula), (axial, axial_formula)):
            check.require(abs(actual - target) < 1e-11, "numeric_heat_trace")
        heat.append({"t": t, "cartan_partial": direct, "cartan_formula": formula,
                     "central_partial": central, "central_formula": central_formula,
                     "axial_partial": axial, "axial_formula": axial_formula})

    return {
        'status':'passed','total_checks':sum(check.counts.values()),'counts':check.counts,
        'jacobi':{'off_diagonal_square':'(m+1)(m+p)','moments':moments},
        'compact_cartan_multiplicities':degeneracies,
        'compact_dual_weights':compact_weights,
        'ordered_compact_spectrum':spectrum,'heat_diagnostics':heat,
        'scope':'Native generator moments, compact-dual section weights, degree multiplicities and heat sums. No arithmetic completion or logarithmic-number candidate.'
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, default=ROOT / "verification/boost-spectral-candidates-diagnostics.json")
    args = parser.parse_args()
    result = run()
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2) + "\n")
    exact = sum(count for name, count in result["counts"].items() if name.startswith("exact_"))
    print(f"PASS: {exact} exact combinatorial checks and {result['total_checks'] - exact} floating diagnostics.")
    print("Native generator moments, compact section weights and heat profiles agree.")
    print(f"Report: {args.json.resolve()}")


if __name__ == "__main__":
    main()
