#!/usr/bin/env python3
"""Finite spectral diagnostics for boost-related Hamiltonian candidates.

Standard library only. Integer degeneracies and Jacobi path moments are exact.
Heat/zeta/phase comparisons use floating point. Stated integral bounds control
omitted mathematical series terms, not floating-point rounding: these are not
interval certificates, operator-domain proofs, or Riemann-zero identifications.
"""

import argparse
import cmath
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


def zeta_partial(s, cutoff):
    return math.fsum(n ** (-s) for n in range(1, cutoff + 1))


def zeta_tail_bound(s, cutoff):
    """For real s>1, sum_(n>N) n^-s <= N^(1-s)/(s-1)."""
    if s <= 1:
        raise ValueError("Convergent real Dirichlet series requires s>1")
    return cutoff ** (1 - s) / (s - 1)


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

    # Finite Dirichlet-convolution expansion of the odd-prime Euler product.
    # Work on integer indices, not rounded logarithmic energies.
    index_cutoff = 128
    odd_primes = [n for n in range(3, index_cutoff + 1, 2)
                  if all(n % d for d in range(2, math.isqrt(n) + 1))]
    coefficients = [0] * (index_cutoff + 1)
    coefficients[1] = 1
    for prime in odd_primes:
        expanded = [0] * (index_cutoff + 1)
        for n in range(1, index_cutoff + 1):
            if coefficients[n]:
                power = 1
                while n * power <= index_cutoff:
                    expanded[n * power] += coefficients[n]
                    power *= prime
        coefficients = expanded
    for n in range(1, index_cutoff + 1):
        check.require(coefficients[n] == int(n % 2 == 1), "exact_odd_prime_euler_coefficient")
        # The axial spectrum starts at 3; its omitted integer 1 must be restored.
        axial_plus_one = int(n == 1) + int(n >= 3 and n % 2 == 1)
        check.require(coefficients[n] == axial_plus_one, "exact_axial_plus_one_coefficient")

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

    spectral_zeta = []
    cutoff = 10000
    rounding_allowance = 5e-14
    for s in (4, 6):
        z = zeta_partial(s, cutoff)
        zm = zeta_partial(s - 1, cutoff)
        full_direct = math.fsum(((k - 1) // 2) * k ** (-s) for k in range(3, cutoff + 1))
        full_formula = (zm - (1 + 2 ** (-s)) * z) / 2
        full_direct_tail = cutoff ** (2 - s) / (2 * (s - 2))
        full_formula_tail = (zeta_tail_bound(s - 1, cutoff) +
                             (1 + 2 ** (-s)) * zeta_tail_bound(s, cutoff)) / 2
        axial_direct = math.fsum(k ** (-s) for k in range(3, cutoff + 1, 2))
        axial_formula = (1 - 2 ** (-s)) * z - 1
        axial_direct_tail = zeta_tail_bound(s, cutoff)
        axial_formula_tail = (1 - 2 ** (-s)) * zeta_tail_bound(s, cutoff)
        central_direct = math.fsum((k - 1) * (3 * k) ** (-s) for k in range(2, cutoff + 1))
        central_formula = 3 ** (-s) * (zm - z)
        central_direct_tail = 3 ** (-s) * cutoff ** (2 - s) / (s - 2)
        central_formula_tail = 3 ** (-s) * (zeta_tail_bound(s - 1, cutoff) + zeta_tail_bound(s, cutoff))
        for name, actual, formula, left_tail, right_tail in (
            ("cartan_full", full_direct, full_formula, full_direct_tail, full_formula_tail),
            ("cartan_axial", axial_direct, axial_formula, axial_direct_tail, axial_formula_tail),
            ("central_full", central_direct, central_formula, central_direct_tail, central_formula_tail),
        ):
            error = abs(actual - formula)
            bound = left_tail + right_tail
            check.require(error <= bound + rounding_allowance, "numeric_spectral_zeta_tail_comparison")
            spectral_zeta.append({"candidate": name, "s": s, "cutoff": cutoff,
                                  "direct_partial": actual, "formula_partial": formula,
                                  "absolute_difference": error, "direct_tail_upper_bound": left_tail,
                                  "formula_tail_absolute_upper_bound": right_tail,
                                  "combined_tail_upper_bound": bound,
                                  "floating_rounding_allowance": rounding_allowance})

    logarithmic = []
    for beta, known_zeta in ((2, math.pi ** 2 / 6), (4, math.pi ** 4 / 90), (6, math.pi ** 6 / 945)):
        heat_log = math.fsum(math.exp(-beta * math.log(n)) for n in range(1, cutoff + 1))
        series = zeta_partial(beta, cutoff)
        tail = zeta_tail_bound(beta, cutoff)
        check.require(abs(heat_log - series) < rounding_allowance, "numeric_log_number_heat")
        check.require(abs(heat_log - known_zeta) <= tail + rounding_allowance,
                      "numeric_log_number_zeta_tail")
        logarithmic.append({"beta": beta, "cutoff": cutoff, "heat_partial": heat_log,
                            "dirichlet_partial": series, "known_zeta_even": known_zeta,
                            "tail_upper_bound": tail})
    # Coherent label transport needs geometric progression of monomial phases:
    # c0=1, c1=2^it, so c2 must equal c1^2=4^it, rather than 3^it.
    t = 1.0
    actual_degree_two = cmath.exp(1j * t * math.log(3))
    required_degree_two = cmath.exp(1j * t * math.log(4))
    phase_defect = abs(actual_degree_two - required_degree_two)
    check.require(phase_defect > 0.25, "numeric_log_number_coherent_label_failure")

    return {
        "status": "passed", "total_checks": sum(check.counts.values()), "counts": check.counts,
        "scope": "Exact finite combinatorics and floating diagnostics; not a complete spectral or RH proof.",
        "jacobi": {"off_diagonal_square": "a_m^2=(m+1)(m+p)", "diagonal": 0, "moments": moments},
        "cartan": {"generator": "H_K=2N1+N2+3", "energies": "2j+ell+3",
                   "multiplicities": degeneracies,
                   "heat_trace": "exp(-3t)/((1-exp(-2t))*(1-exp(-t)))",
                   "spectral_zeta": "(zeta(s-1)-(1+2^(-s))*zeta(s))/2, Re(s)>2",
                   "axial_spectral_zeta": "(1-2^(-s))*zeta(s)-1, Re(s)>1"},
        "central": {"generator": "H_C=3(N1+N2+2)",
                    "heat_trace": "exp(-6t)/(1-exp(-3t))^2",
                    "spectral_zeta": "3^(-s)*(zeta(s-1)-zeta(s)), Re(s)>2"},
        "compact_dual_O3": {"generator": "H_+=2N1+N2-3", "degree_constraint": "j+ell<=3",
                             "weights": compact_weights, "ordered_spectrum": spectrum,
                             "same_carrier_noncompact_offset": "+3", "compact_section_offset": "-3"},
        "odd_prime_product": {"identity": "1+zeta_axial(s)=(1-2^(-s))*zeta(s)=product_(q odd prime)(1-q^(-s))^(-1), Re(s)>1",
                              "finite_index_cutoff": index_cutoff, "primes": odd_primes,
                              "coefficients_n_1_to_cutoff": coefficients[1:],
                              "scope": "Exact finite Dirichlet coefficients; no Riemann-zero spectral identification."},
        "heat_diagnostics": heat, "spectral_zeta_diagnostics": spectral_zeta,
        "log_number": {"generator": "H_log=log(N+1) on the anchor cyclic sector, with multiplicity one",
                       "heat_trace": "zeta(beta), beta>1", "heat_diagnostics": logarithmic,
                       "coherent_label_probe": {"t": t, "degree_two_phase_defect": phase_defect,
                                                "required_identity": "3^(it)=4^(it)",
                                                "interpretation": "Fails coherent-label transport at t=1; not a full DRK invalidity claim."},
                       "full_CH2_multiplicity_warning": "On the full degree spaces log(N+1) instead has heat trace zeta(beta-1)."},
        "tail_bounds": "sum_(n>N)n^(-q) <= N^(1-q)/(q-1), q>1; full multiplicity <= n/2 or n as stated.",
        "arithmetic_warning": "These identities do not identify Riemann zeros with eigenvalues or manufacture a prime trace formula."
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, default=ROOT / "checks/boost-spectral-candidates-diagnostics.json")
    args = parser.parse_args()
    result = run()
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2) + "\n")
    exact = sum(count for name, count in result["counts"].items() if name.startswith("exact_"))
    print(f"PASS: {exact} exact combinatorial checks and {result['total_checks'] - exact} floating diagnostics.")
    print("Gamma/Jacobi moments, compact multiplicities and heat/zeta formulas agree; log-number flow fails the coherent-label probe.")
    print(f"Report: {args.json.resolve()}")


if __name__ == "__main__":
    main()
