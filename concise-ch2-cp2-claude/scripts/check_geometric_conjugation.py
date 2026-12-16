#!/usr/bin/env python3
"""Finite diagnostics for geometric conjugation versus a complex Galois projection.

Exact Gaussian rational tests use the maintained degree-three ball kernel,
weighted real boost, and polynomial Hamiltonian core. Mellin phase probes use
the existing Lanczos implementation and explicit tolerances. These checks do
not construct an arithmetic sector or establish any statement about zeros.
"""

import argparse
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path

from check_arithmetic_gamma_factorization import (
    Checks, PHASE_TOLERANCE, c_geom_twice, c_r, gamma_ratio,
)
from check_ball_family import ONE, ZERO, add, conj, mul, neg, scale
from check_carried_anchor_transport import scalar
from check_matrix_examples import (
    boost, encode, fractional_action, identity, kernel_shape, matmul, power, total,
)


ROOT = Path(__file__).resolve().parents[1]
IMAGINARY = scalar(0, 1)


def conjugate_point(point):
    return [conj(value) for value in point]


def polynomial_add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for index, coefficient in polynomial.items():
            value = add(result.get(index, ZERO), coefficient)
            if value == ZERO:
                result.pop(index, None)
            else:
                result[index] = value
    return result


def polynomial_scale(value, polynomial):
    return {index: mul(value, coefficient) for index, coefficient in polynomial.items()
            if mul(value, coefficient) != ZERO}


def geometric_conjugation(polynomial):
    return {index: conj(coefficient) for index, coefficient in polynomial.items()}


def monomial_multiply(index, polynomial):
    return {tuple(a + b for a, b in zip(index, old)): coefficient
            for old, coefficient in polynomial.items()}


def derivative(polynomial, mode):
    result = {}
    for index, coefficient in polynomial.items():
        if index[mode]:
            target = list(index)
            target[mode] -= 1
            result[tuple(target)] = scale(index[mode], coefficient)
    return result


def hamiltonian(polynomial):
    first, second = derivative(polynomial, 0), derivative(polynomial, 1)
    real_generator = polynomial_add(
        monomial_multiply((2, 0), first), polynomial_scale(neg(ONE), first),
        monomial_multiply((1, 1), second),
        polynomial_scale(scalar(3), monomial_multiply((1, 0), polynomial)))
    return polynomial_scale(neg(IMAGINARY), real_generator)


def polynomial_inner(left, right):
    # Degree-three two-ball kernel has coefficient (m+n+2)!/(2 m! n!).
    return total(scale(F(2 * math.factorial(m) * math.factorial(n), math.factorial(m + n + 2)),
                       mul(conj(coefficient), right.get((m, n), ZERO)))
                 for (m, n), coefficient in left.items())


def projection(polynomial, sign):
    return polynomial_scale(scalar(F(1, 2)), polynomial_add(
        polynomial, polynomial_scale(scalar(sign), geometric_conjugation(polynomial))))


def run():
    checks = Checks()
    real_boost = boost(2)
    inverse_boost = [row[:] for row in real_boost]
    inverse_boost[0][2] = neg(inverse_boost[0][2])
    inverse_boost[2][0] = neg(inverse_boost[2][0])
    checks.require(matmul(real_boost, inverse_boost) == identity(3), "exact_boost_inverse")
    points = [
        [scalar(F(1, 2)), ZERO], [scalar(0, F(1, 2)), ZERO],
        [scalar(F(1, 5), F(1, 7)), scalar(F(-1, 6), F(1, 8))],
        [scalar(F(-1, 4), F(1, 9)), scalar(F(1, 7), F(-1, 5))],
    ]
    coefficients = [ONE, IMAGINARY, scalar(F(2, 3), F(-3, 5))]

    def weighted_section_action(z, w, coefficient=ONE):
        predecessor, denominator, _ = fractional_action(inverse_boost, z)
        return mul(coefficient, mul(power(denominator, -3), kernel_shape(predecessor, w)))

    for z in points:
        checks.require(total(mul(value, conj(value)) for value in z)[0] < 1,
                       "exact_complex_interior_point")
        predecessor, denominator, _ = fractional_action(inverse_boost, z)
        reflected_predecessor, reflected_denominator, _ = fractional_action(inverse_boost, conjugate_point(z))
        checks.require(reflected_predecessor == conjugate_point(predecessor)
                       and reflected_denominator == conj(denominator), "exact_real_weighted_chart_conjugation")
        for w in points:
            section_value = kernel_shape(z, w)
            conjugated_section = conj(kernel_shape(conjugate_point(z), w))
            checks.require(conjugated_section == kernel_shape(z, conjugate_point(w)),
                           "exact_conjugated_kernel_section_label")
            checks.require(kernel_shape(conjugate_point(z), conjugate_point(w)) == conj(section_value),
                           "exact_kernel_Gram_conjugation")
            transported_w, forward_denominator, _ = fractional_action(real_boost, w)
            actual = weighted_section_action(z, w)
            section_law = mul(power(conj(forward_denominator), -3), kernel_shape(z, transported_w))
            checks.require(actual == section_law, "exact_actual_weighted_section_transport")
            checks.require(weighted_section_action(z, conjugate_point(w))
                           == conj(weighted_section_action(conjugate_point(z), w)),
                           "exact_conjugation_commutes_weighted_real_boost")
            for coefficient in coefficients:
                checks.require(conj(mul(coefficient, kernel_shape(conjugate_point(z), w)))
                               == mul(conj(coefficient), conjugated_section), "exact_section_antilinearity")
                checks.require(conj(weighted_section_action(conjugate_point(z), w, coefficient))
                               == weighted_section_action(z, conjugate_point(w), conj(coefficient)),
                               "exact_scalar_weighted_boost_antilinear_commutation")

    witness_z, witness_w = points[:2]
    gram = kernel_shape(witness_z, witness_w)
    expected = (F(3328, 4913), F(-3008, 4913))
    checks.require(gram == expected, "exact_nonreal_Gram_witness_value")
    conjugated_gram = kernel_shape(conjugate_point(witness_z), conjugate_point(witness_w))
    checks.require(conjugated_gram == conj(gram) and conjugated_gram != gram,
                   "no_complex_linear_unitary_can_conjugate_all_labels")
    checks.require(kernel_shape(witness_z, witness_z)
                   == kernel_shape(conjugate_point(witness_z), conjugate_point(witness_z)),
                   "exact_kernel_section_norm_preserved")

    polynomials = [{(m, n): coefficient} for m in range(4) for n in range(4 - m)
                   for coefficient in coefficients]
    polynomials.append({(0, 0): scalar(2, 1), (1, 0): scalar(F(1, 3), F(-1, 2)),
                        (0, 2): scalar(F(-2, 5), F(3, 7))})
    for polynomial in polynomials:
        conjugated = geometric_conjugation(polynomial)
        checks.require(geometric_conjugation(conjugated) == polynomial, "exact_C_involution")
        checks.require(geometric_conjugation(polynomial_scale(IMAGINARY, polynomial))
                       == polynomial_scale(neg(IMAGINARY), conjugated), "exact_C_anti_complex_linearity")
        checks.require(geometric_conjugation(hamiltonian(polynomial))
                       == polynomial_scale(neg(ONE), hamiltonian(conjugated)), "exact_C_H_anticommutation")
        plus, minus = projection(polynomial, 1), projection(polynomial, -1)
        checks.require(polynomial_add(plus, minus) == polynomial, "exact_real_projection_decomposition")
        checks.require(projection(plus, 1) == plus and projection(minus, -1) == minus,
                       "exact_real_projection_idempotence")
        checks.require(projection(plus, -1) == {} and projection(minus, 1) == {},
                       "exact_real_projection_complementarity")
        checks.require(geometric_conjugation(plus) == plus
                       and geometric_conjugation(minus) == polynomial_scale(neg(ONE), minus),
                       "exact_real_projection_eigenspaces")
        checks.require(projection(polynomial_scale(IMAGINARY, plus), -1) == polynomial_scale(IMAGINARY, plus)
                       and projection(polynomial_scale(IMAGINARY, minus), 1) == polynomial_scale(IMAGINARY, minus),
                       "exact_i_exchanges_real_projection_ranges")
        checks.require(polynomial_inner(plus, minus)[0] == 0, "exact_projection_real_orthogonality")
        checks.require(polynomial_inner(conjugated, geometric_conjugation(polynomials[-1]))
                       == conj(polynomial_inner(polynomial, polynomials[-1])), "exact_polynomial_antiunitary_Gram")
    real_constant, imaginary_constant = {(0, 0): ONE}, {(0, 0): IMAGINARY}
    checks.require(projection(imaginary_constant, 1) != polynomial_scale(IMAGINARY, projection(real_constant, 1)),
                   "real_projection_not_complex_linear")
    checks.require(polynomial_inner(real_constant, imaginary_constant) == IMAGINARY,
                   "real_projection_ranges_not_complex_orthogonal")

    def amplitude(gamma):
        return complex(1, gamma / 3) * math.exp(-gamma * gamma / 16)

    mellin_rows = []
    for t in (0.25, 0.5, 1.0, 2.0):
        gamma = 2 * t
        psi = amplitude(gamma)
        c3 = gamma_ratio(1.5, gamma / 2)
        conjugation_error = abs(amplitude(-gamma).conjugate() - psi)
        actual_reflection = c3 * amplitude(-gamma)
        fixed_real_formula = c3 * psi.conjugate()
        reflected_at_negative = gamma_ratio(1.5, -gamma / 2) * amplitude(gamma)
        preserved_real_form_error = abs(reflected_at_negative.conjugate() - actual_reflection)
        phase_defect = abs(c_geom_twice(t) - c_r(t))
        amplitude_defect = abs(actual_reflection - c_r(t) * psi.conjugate())
        checks.require(conjugation_error < PHASE_TOLERANCE, "floating_Mellin_C_fixed_amplitude")
        checks.require(abs(actual_reflection - fixed_real_formula) < PHASE_TOLERANCE,
                       "floating_full_geometric_phase_on_C_fixed_amplitude")
        checks.require(preserved_real_form_error < PHASE_TOLERANCE, "floating_geometric_reflection_preserves_C_real_form")
        checks.require(phase_defect > 1e-3 and amplitude_defect > 1e-3,
                       "C_fixed_real_form_does_not_extract_Riemann_phase")
        mellin_rows.append({"arithmetic_frequency_t": t, "geometric_frequency_gamma": gamma,
                            "C_fixed_error": conjugation_error,
                            "geometric_reflection_C_fixed_error": preserved_real_form_error,
                            "c3_2t_minus_cR_t_magnitude": phase_defect,
                            "actual_minus_proposed_amplitude_magnitude": amplitude_defect})

    dependencies = [Path(__file__).resolve(), *[ROOT / "scripts" / name for name in (
        "check_arithmetic_gamma_factorization.py", "check_zeta_gamma_transport.py",
        "check_ball_family.py", "check_carried_anchor_transport.py", "check_matrix_examples.py")]]
    return {
        "status": "all geometric conjugation diagnostics passed",
        "total_checks": sum(checks.counts.values()), "counts": checks.counts,
        "evidence_categories": {
            "exact": "Gaussian rational interior kernel values, actual weighted chart transport, and polynomial-core identities; no floating tolerances.",
            "floating": "Four natural Mellin phase/amplitude probes using the existing standard-library Lanczos implementation.",
            "analytic_scope": "Finite checks support the displayed algebraic formulas. Completed Hilbert-space statements and unbounded-operator domains are not formalized by these tests."},
        "provenance": {"source_sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                                         for path in dependencies}, "floating_absolute_tolerance": PHASE_TOLERANCE},
        "geometry": {
            "kernel": "K3(z,w)=(1-z1 conjugate(w1)-z2 conjugate(w2))^(-3)",
            "conjugation": "C f(z)=conjugate(f(conjugate(z))); C k_w=k_(conjugate(w))",
            "linearity": "C(alpha f)=conjugate(alpha) C f; C is antiunitary and is not complex-linear.",
            "real_boost": "B=[[5/4,0,3/4],[0,1,0],[3/4,0,5/4]]",
            "actual_weighted_action": "U_B f(z)=j(B^-1,z)^(-3) f(B^-1.z); U_B k_w=conjugate(j(B,w))^(-3) k_(B.w)",
            "boost_compatibility": "C U_B=U_B C for real B. For U_t=exp(itH), anti-linearity implies C H=-H C.",
            "Hamiltonian": "H=-i[(z1^2-1) partial_z1+z1 z2 partial_z2+3 z1] on the polynomial core.",
            "exact_point_count": len(points), "polynomial_inputs": len(polynomials)},
        "nonreal_Gram_counterexample": {
            "z": [encode(value) for value in witness_z], "w": [encode(value) for value in witness_w],
            "K3_z_w": encode(gram), "K3_conjugate_z_conjugate_w": encode(conjugated_gram),
            "conclusion": "A complex-linear unitary sending every k_w to k_(conjugate(w)) would preserve this Gram entry. The entry is conjugated and unequal, so no such complex-linear unitary exists."},
        "real_projections": {
            "formula": "P_plus/minus=(I+/-C)/2 are projections on the underlying real Hilbert space.",
            "ranges": "C f=f and C f=-f; multiplication by i exchanges these real ranges.",
            "orthogonality": "The ranges are orthogonal for Re<.,.>, not for the complex inner product: <1,i>=i.",
            "Hamiltonian": "The boost preserves each real range, while its complex Hamiltonian H exchanges them on its invariant core.",
            "conclusion": "These are real forms, not complex Galois-character subspaces or complex-linear reducing projections."},
        "Mellin": {
            "C_action": "C_hat psi(gamma)=conjugate(psi(-gamma))",
            "fixed_condition": "C_hat psi=psi iff psi(-gamma)=conjugate(psi(gamma)).",
            "actual_reflection_on_real_form": "W3 psi(gamma)=c3(gamma) conjugate(psi(gamma)); the complete geometric gamma phase remains.",
            "amplitude": "psi(gamma)=(1+i gamma/3) exp(-gamma^2/16)",
            "comparison_convention": "Compare geometric gamma=2t with arithmetic t, keeping the existing natural Mellin decoder fixed.",
            "samples": mellin_rows},
        "limits": [
            "Coordinate conjugation is anti-holomorphic on labels and antiunitary on sections; it is not the supplied complex-linear Gal(Q(i)/Q) character involution from the arithmetic direct-sum model.",
            "The exact real-structure compatibility with the boost does not isolate the Riemann arithmetic factor.",
            "No claim excludes every possible geometric arithmetic observable or projection in the full boost commutant.",
            "No arithmetic spectrum, Euler product, or conclusion about Riemann zeros is derived."],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Write the checked JSON diagnostic snapshot")
    args = parser.parse_args()
    result = run()
    if args.write:
        target = ROOT / "checks/geometric-conjugation-diagnostics.json"
        target.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['status']}: {result['total_checks']} checks.")
