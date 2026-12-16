#!/usr/bin/env python3
"""Path A diagnostics: archimedean gamma factors and finite Gaussian Euler factors.

The gamma identities are analytically exact formulas, numerically checked with
the repository's standard-library Lanczos implementation. Finite Euler factors
at positive integral s and finite Gaussian norm counts use exact integers and
Fractions. No Euler product on the critical line is used as a convergent
representation of a zeta/L-function, and no spectral/DRK identification follows.
"""

import argparse
import cmath
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import platform

from check_zeta_gamma_transport import log_gamma, multiplier, natural_parity_phase


ROOT = Path(__file__).resolve().parents[1]
PHASE_TOLERANCE = 3e-12
FACTOR_TOLERANCE = 3e-12
EULER_TOLERANCE = 2e-13
OPERATOR_TOLERANCE = 1e-12


def encode(value):
    return {"real": value.real, "imag": value.imag}


class Checks:
    def __init__(self):
        self.counts = {}

    def require(self, condition, category):
        if not condition:
            raise AssertionError(category)
        self.counts[category] = self.counts.get(category, 0) + 1


def archimedean_log(which, s):
    s = complex(s)
    if which == "R":
        return -s * math.log(math.pi) / 2 + log_gamma(s / 2)
    if which == "beta":
        return s * math.log(2) - (s + 1) * math.log(math.pi) / 2 + log_gamma((s + 1) / 2)
    if which == "Gaussian":
        return math.log(2) - s * math.log(math.pi) + log_gamma(s)
    raise ValueError(which)


def gamma_ratio(real_part, t):
    return cmath.exp(log_gamma(real_part - 1j * t) - log_gamma(real_part + 1j * t))


def c_r(t):
    return cmath.exp(1j * t * math.log(math.pi)) * gamma_ratio(0.25, t / 2)


def c_beta(t):
    return cmath.exp(1j * t * math.log(math.pi / 4)) * gamma_ratio(0.75, t / 2)


def c_geom_twice(t):
    return gamma_ratio(1.5, t)


def finite_shift(t):
    return (0.5 - 1j * t) / (0.5 + 1j * t)


def normalization_phase(t):
    return cmath.exp(-2j * t * math.log(math.pi))


def primes_up_to(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, math.isqrt(p) + 1))]


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def local_gaussian_norms(p):
    if p == 2:
        return [2]
    return [p, p] if p % 4 == 1 else [p * p]


def exact_euler_factors(p, exponent):
    x = Fraction(1, p ** exponent)
    riemann = 1 / (1 - x)
    beta = 1 / (1 - chi4(p) * x)
    gaussian = math.prod(1 / (1 - Fraction(1, norm ** exponent))
                         for norm in local_gaussian_norms(p))
    return riemann, beta, gaussian


def complex_euler_factors(p, s):
    x = cmath.exp(-s * math.log(p))
    riemann = 1 / (1 - x)
    beta = 1 / (1 - chi4(p) * x)
    gaussian = math.prod(1 / (1 - cmath.exp(-s * math.log(norm)))
                         for norm in local_gaussian_norms(p))
    return riemann, beta, gaussian


def finite_euler_products(primes, s):
    result = [1 + 0j, 1 + 0j, 1 + 0j]
    for p in primes:
        result = [a * b for a, b in zip(result, complex_euler_factors(p, s))]
    return result


def run():
    checks = Checks()
    gamma_accuracy = []
    for value in (0.25, 0.5, 0.75, 1.0, 1.5, 3.0, 7.5, 12.0):
        error = abs(log_gamma(value).real - math.lgamma(value))
        checks.require(error < 5e-14, "Lanczos_real_log_gamma")
        gamma_accuracy.append({"argument": value, "absolute_log_error": error})
    for value in (0.25 + 0.1j, 0.75 + 1.3j, 1.5 + 8j, 0.5 + 20j):
        error = abs(cmath.exp(log_gamma(value + 1) - log_gamma(value)) / value - 1)
        checks.require(error < FACTOR_TOLERANCE, "Lanczos_complex_recurrence")
        gamma_accuracy.append({"argument": encode(value), "recurrence_relative_error": error})

    duplication_rows = []
    for real in (0.5, 1.25, 2.0):
        for imag in (0.0, 0.5, 2.0, 8.0, 20.0):
            s = complex(real, imag)
            ratio = cmath.exp(archimedean_log("R", s) + archimedean_log("beta", s)
                             - archimedean_log("Gaussian", s))
            error = abs(ratio - 1)
            checks.require(error < FACTOR_TOLERANCE, "normalized_archimedean_duplication")
            duplication_rows.append({"s": encode(s), "A_R_A_beta_over_A_Gaussian": encode(ratio),
                                     "relative_error_from_one": error})

    phase_rows = []
    t_grid = (-20.0, -8.0, -2.0, -1.0, -0.25, 0.0, 0.125, 0.5, 1.0, 2.0, 8.0, 20.0)
    factors = {"R": c_r, "beta": c_beta, "geometric_twice": c_geom_twice,
               "finite_shift": finite_shift, "normalization": normalization_phase}
    for t in t_grid:
        values = {name: function(t) for name, function in factors.items()}
        reconstructed = finite_shift(t) * normalization_phase(t) * c_r(t) * c_beta(t)
        error = abs(c_geom_twice(t) - reconstructed)
        checks.require(error < PHASE_TOLERANCE, "geometric_phase_reconstruction")
        checks.require(abs(c_r(t) - multiplier(t)) < PHASE_TOLERANCE, "existing_R_phase_normalization")
        checks.require(abs(c_geom_twice(t) - natural_parity_phase(2 * t)) < PHASE_TOLERANCE,
                       "existing_geometric_phase_normalization")
        normalized_errors = {}
        s = 0.5 + 1j * t
        for which, expected in (("R", c_r(t)), ("beta", c_beta(t)),
                                ("Gaussian", c_r(t) * c_beta(t))):
            ratio = cmath.exp(archimedean_log(which, 1 - s) - archimedean_log(which, s))
            normalized_errors[which] = abs(ratio - expected)
            checks.require(normalized_errors[which] < PHASE_TOLERANCE,
                           "normalized_archimedean_reflection_ratio")
        max_unit_error = max(abs(abs(value) - 1) for value in values.values())
        max_reciprocal_error = max(abs(values[name] * function(-t) - 1)
                                   for name, function in factors.items())
        max_conjugation_error = max(abs(function(-t) - values[name].conjugate())
                                    for name, function in factors.items())
        checks.require(max_unit_error < PHASE_TOLERANCE, "archimedean_unit_modulus")
        checks.require(max_reciprocal_error < PHASE_TOLERANCE, "archimedean_reciprocal_phase")
        checks.require(max_conjugation_error < PHASE_TOLERANCE, "archimedean_conjugate_phase")
        phase_rows.append({"t": t, "factors": {name: encode(value) for name, value in values.items()},
                           "geometric_reconstruction_error": error,
                           "normalized_factor_ratio_errors": normalized_errors,
                           "maximum_unit_modulus_error": max_unit_error,
                           "maximum_reciprocal_error": max_reciprocal_error,
                           "maximum_conjugation_error": max_conjugation_error})

    local_rows = []
    primes = primes_up_to(97)
    for p in primes:
        # Coefficients of 1/((1-x)(1-chi4(p)x)), independently compared
        # with the ramified/split/inert Gaussian norm Euler factors.
        coefficients = []
        for k in range(9):
            actual = sum(chi4(p) ** j for j in range(k + 1))
            expected = 1 if p == 2 else (k + 1 if p % 4 == 1 else int(k % 2 == 0))
            checks.require(actual == expected, "exact_local_formal_coefficient")
            coefficients.append(actual)
        exact_rows = []
        for exponent in (2, 3, 4):
            riemann, beta, gaussian = exact_euler_factors(p, exponent)
            checks.require(riemann * beta == gaussian, "exact_local_rational_factorization")
            exact_rows.append({"s": exponent, "zeta_local": str(riemann), "beta_local": str(beta),
                               "Gaussian_local": str(gaussian)})
        local_rows.append({"prime": p, "chi4": chi4(p),
                           "type": "ramified" if p == 2 else ("split" if p % 4 == 1 else "inert"),
                           "Gaussian_prime_ideal_norms": local_gaussian_norms(p),
                           "coefficients_through_degree_8": coefficients,
                           "exact_positive_integer_s_factors": exact_rows})

    exact_products = []
    finite_phase_rows = []
    for cutoff in (7, 31, 97):
        selected = [p for p in primes if p <= cutoff]
        for exponent in (2, 3):
            values = [Fraction(1), Fraction(1), Fraction(1)]
            for p in selected:
                values = [a * b for a, b in zip(values, exact_euler_factors(p, exponent))]
            checks.require(values[0] * values[1] == values[2], "exact_finite_Euler_product")
            exact_products.append({"prime_cutoff": cutoff, "s": exponent,
                                   "zeta_finite": str(values[0]), "beta_finite": str(values[1]),
                                   "Gaussian_norm_finite": str(values[2]), "exact_identity": True})
        for sigma in (0.5, 1.25, 2.0):
            for t in (0.0, 0.5, 2.0, 8.0):
                s = complex(sigma, t)
                plus = finite_euler_products(selected, s)
                minus = finite_euler_products(selected, s.conjugate())
                phases = [a / b for a, b in zip(minus, plus)]
                product_error = abs(plus[0] * plus[1] / plus[2] - 1)
                phase_error = abs(phases[0] * phases[1] - phases[2])
                unit_error = max(abs(abs(value) - 1) for value in phases)
                checks.require(product_error < EULER_TOLERANCE, "floating_finite_Euler_product")
                checks.require(phase_error < EULER_TOLERANCE, "finite_arithmetic_phase_reconstruction")
                checks.require(unit_error < EULER_TOLERANCE, "finite_arithmetic_unitary_phase")
                finite_phase_rows.append({"prime_cutoff": cutoff, "s": encode(s),
                                          "finite_product_relative_error": product_error,
                                          "phase_product_error": phase_error,
                                          "unit_modulus_error": unit_error,
                                          "finite_Gaussian_phase": encode(phases[2])})

    # Independent finite lattice enumeration tests r_2(m)/4 = sum_(d|m) chi4(d).
    norm_bound = 512
    radius = math.isqrt(norm_bound)
    norm_counts = [0] * (norm_bound + 1)
    for a in range(-radius, radius + 1):
        for b in range(-radius, radius + 1):
            norm = a * a + b * b
            if 1 <= norm <= norm_bound:
                norm_counts[norm] += 1
    norm_rows = []
    for norm in range(1, norm_bound + 1):
        divisor_sum = sum(chi4(d) for d in range(1, norm + 1) if norm % d == 0)
        checks.require(norm_counts[norm] == 4 * divisor_sum, "exact_finite_Gaussian_norm_count")
        if norm <= 32 or norm in (64, 128, 256, 512):
            norm_rows.append({"norm": norm, "integer_lattice_points": norm_counts[norm],
                              "divisor_character_sum": divisor_sum})

    # The actual transverse parity supplies reducing axial sectors, but these
    # are not the two supplied arithmetic character channels in this decoder.
    def multiply3(a, b):
        return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    g_perp = [[-1, 0, 0], [0, 1, 0], [0, 0, -1]]
    axial_boost = [[Fraction(5, 4), 0, Fraction(3, 4)], [0, 1, 0],
                   [Fraction(3, 4), 0, Fraction(5, 4)]]
    checks.require(math.prod(g_perp[i][i] for i in range(3)) == 1, "exact_shared_parity_carrier_determinant")
    for sign in (-1, 1):
        form = [[1, 0, 0], [0, 1, 0], [0, 0, sign]]
        checks.require(multiply3(multiply3(g_perp, form), g_perp) == form,
                       "exact_shared_parity_preserves_both_forms")
    checks.require(multiply3(g_perp, axial_boost) == multiply3(axial_boost, g_perp),
                   "exact_shared_parity_commutes_axial_boost")
    point = [Fraction(1, 3), Fraction(1, 4), Fraction(1)]
    image = [sum(g_perp[i][j] * point[j] for j in range(3)) for i in range(3)]
    checks.require([image[i] / image[2] for i in range(2)] == [point[0], -point[1]],
                   "exact_shared_parity_projective_action")
    checks.require(image[2] ** -3 == -1, "exact_degree_three_line_character")
    transverse_rows = []
    for ell in range(6):
        coefficient = Fraction(math.factorial(ell + 2), 2 * math.factorial(ell))
        for degree in range(6):
            original = Fraction(math.factorial(2 + ell + degree),
                                2 * math.factorial(ell) * math.factorial(degree))
            decomposed = coefficient * Fraction(math.factorial(ell + degree + 2),
                                                math.factorial(ell + 2) * math.factorial(degree))
            checks.require(original == decomposed, "exact_transverse_kernel_coefficient")
        transverse_rows.append({"transverse_degree": ell, "axial_kernel_degree": 3 + ell,
                                "kernel_coefficient": str(coefficient),
                                "J_perp_eigenvalue": (-1) ** ell,
                                "actual_g_perp_section_eigenvalue": -(-1) ** ell,
                                "total_reflection_phase": f"{(-1) ** ell} * c_{3 + ell}(gamma)"})
    parity_phase_rows = []
    for t in (0.25, 0.5, 1.0, 2.0):
        even_phase, odd_phase = gamma_ratio(1.5, t), -gamma_ratio(2.0, t)
        even_defect, odd_defect = abs(even_phase - c_r(t)), abs(odd_phase - c_beta(t))
        checks.require(even_defect > 1e-3, "natural_even_transverse_sector_not_Riemann_phase")
        checks.require(odd_defect > 1e-3, "natural_odd_transverse_sector_not_beta_phase")
        parity_phase_rows.append({"arithmetic_t": t, "geometric_gamma": 2 * t,
                                  "ell_zero_phase_c3_2t": encode(even_phase),
                                  "ell_one_phase_minus_c4_2t": encode(odd_phase),
                                  "even_Riemann_absolute_defect": even_defect,
                                  "odd_beta_absolute_defect": odd_defect})

    # A finite symmetric spectral grid illustrates reflection algebra only.
    # It is not a discretization claim about the geometric Hilbert space.
    grid = [-2.0, -1.0, -0.25, 0.0, 0.25, 1.0, 2.0]
    test_vector = [complex(1 + i / 7, (-1) ** i / 3) for i in range(len(grid))]

    def reflect(vector):
        return list(reversed(vector))

    def spectral_reflection(function, vector):
        return [function(t) * value for t, value in zip(grid, reflect(vector))]

    def maximum_difference(a, b):
        return max(abs(x - y) for x, y in zip(a, b))

    operator_rows = []
    for name, function in (("R", c_r), ("beta", c_beta), ("geometric_twice", c_geom_twice)):
        reflected = spectral_reflection(function, test_vector)
        square_error = maximum_difference(spectral_reflection(function, reflected), test_vector)
        norm_error = abs(sum(abs(x) ** 2 for x in reflected) - sum(abs(x) ** 2 for x in test_vector))
        plus = [(a + b) / 2 for a, b in zip(test_vector, reflected)]
        minus = [(a - b) / 2 for a, b in zip(test_vector, reflected)]
        plus_error = maximum_difference(spectral_reflection(function, plus), plus)
        minus_error = maximum_difference(spectral_reflection(function, minus), [-x for x in minus])
        orthogonality_error = abs(sum(a.conjugate() * b for a, b in zip(plus, minus)))
        for error in (square_error, norm_error, plus_error, minus_error, orthogonality_error):
            checks.require(error < OPERATOR_TOLERANCE, "finite_spectral_reflection_projection")
        operator_rows.append({"factor": name, "involution_error": square_error,
                              "norm_squared_error": norm_error, "plus_projection_eigenspace_error": plus_error,
                              "minus_projection_eigenspace_error": minus_error,
                              "projection_orthogonality_error": orthogonality_error})
    composition = spectral_reflection(c_r, spectral_reflection(c_beta, test_vector))
    expected_ratio = [c_r(t) / c_beta(t) * value for t, value in zip(grid, test_vector)]
    checks.require(maximum_difference(composition, expected_ratio) < OPERATOR_TOLERANCE,
                   "two_reflections_give_ratio_multiplier")
    inserted_reflection = spectral_reflection(c_r, reflect(spectral_reflection(c_beta, test_vector)))
    reconstructed = [finite_shift(t) * normalization_phase(t) * value
                     for t, value in zip(grid, inserted_reflection)]
    operator_reconstruction_error = maximum_difference(reconstructed, spectral_reflection(c_geom_twice, test_vector))
    checks.require(operator_reconstruction_error < OPERATOR_TOLERANCE,
                   "three_reflection_geometric_reconstruction")

    # A supplied two-character direct sum keeps both factors separately.
    # This bookkeeping construction is additional to their scalar product.
    def matmul2(a, b):
        return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]

    def matrix_error(a, b):
        return max(abs(a[i][j] - b[i][j]) for i in range(2) for j in range(2))

    character = [[1, 0], [0, -1]]
    project_r, project_beta = [[1, 0], [0, 0]], [[0, 0], [0, 1]]
    checks.require(matmul2(character, character) == [[1, 0], [0, 1]], "exact_character_involution")
    checks.require(matmul2(project_r, project_r) == project_r, "exact_character_projection")
    checks.require(matmul2(project_beta, project_beta) == project_beta, "exact_character_projection")
    checks.require(matmul2(project_r, project_beta) == [[0, 0], [0, 0]], "exact_character_projection")
    character_rows = []
    for t in t_grid:
        operator = [[c_r(t), 0], [0, c_beta(t)]]
        determinant = operator[0][0] * operator[1][1] - operator[0][1] * operator[1][0]
        determinant_error = abs(determinant - c_r(t) * c_beta(t))
        projected_r = matmul2(matmul2(project_r, operator), project_r)
        projected_beta = matmul2(matmul2(project_beta, operator), project_beta)
        checks.require(matrix_error(projected_r, [[c_r(t), 0], [0, 0]]) < OPERATOR_TOLERANCE,
                       "supplied_character_R_factor_compression")
        checks.require(matrix_error(projected_beta, [[0, 0], [0, c_beta(t)]]) < OPERATOR_TOLERANCE,
                       "supplied_character_beta_factor_compression")
        checks.require(matrix_error(matmul2(character, operator), matmul2(operator, character)) < OPERATOR_TOLERANCE,
                       "supplied_character_commutes_with_direct_sum")
        checks.require(determinant_error < OPERATOR_TOLERANCE, "direct_sum_determinant_factor_product")
        character_rows.append({"t": t, "determinant": encode(determinant),
                               "determinant_product_error": determinant_error,
                               "R_character_compressed_factor": encode(projected_r[0][0]),
                               "beta_character_compressed_factor": encode(projected_beta[1][1])})

    sources = [Path(__file__).resolve(), ROOT / "scripts/check_zeta_gamma_transport.py"]
    return {
        "status": "all arithmetic gamma factorization diagnostics passed",
        "total_checks": sum(checks.counts.values()), "counts": checks.counts,
        "provenance": {"python": platform.python_version(), "dependencies": "Python standard library only",
                       "gamma_implementation": "Imported log_gamma from check_zeta_gamma_transport.py; Lanczos g=7 with reflection",
                       "source_sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                                         for path in sources}},
        "evidence_categories": {
            "exact": "Integer local coefficients, Fraction finite Euler products, and finite lattice norm counts.",
            "floating": "Lanczos archimedean factors, complex finite Euler products, and finite-grid operator probes.",
            "analytic_formulas": "General identities recorded below follow gamma recurrence/duplication and finite factor algebra; these numerical checks are not interval certificates or Lean proofs."},
        "tolerances": {"archimedean_factor_relative": FACTOR_TOLERANCE, "phase_absolute": PHASE_TOLERANCE,
                       "finite_Euler_relative_and_phase_absolute": EULER_TOLERANCE,
                       "finite_operator_absolute": OPERATOR_TOLERANCE},
        "normalizations": {
            "A_R": "A_R(s)=pi^(-s/2) Gamma(s/2)",
            "Gamma_R": "Gamma_R(s)=pi^(-s/2) Gamma(s/2)",
            "Gamma_C": "Gamma_C(s)=2(2pi)^(-s) Gamma(s)",
            "A_beta": "A_beta(s)=2^s Gamma_R(s+1)=2^s pi^(-(s+1)/2) Gamma((s+1)/2)",
            "A_Gaussian": "A_G(s)=2^s Gamma_C(s)=2 pi^(-s) Gamma(s)",
            "duplication": "A_R(s) A_beta(s)=A_G(s), exactly with the manuscript normalization.",
            "conventional_beta_normalization": "A_beta is one half of (4/pi)^((s+1)/2) Gamma((s+1)/2). This constant has no effect on its reflection phase.",
            "c_R": "c_R(t)=A_R(1/2-it)/A_R(1/2+it)=pi^(it) Gamma(1/4-it/2)/Gamma(1/4+it/2)",
            "c_beta": "c_beta(t)=A_beta(1/2-it)/A_beta(1/2+it)=(pi/4)^(it) Gamma(3/4-it/2)/Gamma(3/4+it/2)",
            "c_geom": "c_geom(gamma)=Gamma(3/2-i gamma/2)/Gamma(3/2+i gamma/2)",
            "reconstruction": "c_geom(2t)=((1/2-it)/(1/2+it))*pi^(-2it)*c_R(t)*c_beta(t)",
            "derivation": "Gamma(3/2-it)=(1/2-it)Gamma(1/2-it); apply duplication with z=1/4-it/2 and divide by its conjugate. Powers of 2 combine with (pi/4)^(it), leaving the stated pi^(-2it).",
            "reciprocal_identity": "Every displayed real-t factor has c(-t)=conjugate(c(t))=1/c(t), and c(0)=1."},
        "Lanczos_accuracy_checks": gamma_accuracy,
        "normalized_archimedean_duplication_checks": duplication_rows,
        "archimedean_phase_checks": phase_rows,
        "arithmetic_identity": {
            "character": "chi4(p)=0 for p=2; +1 for p=1 mod 4; -1 for p=3 mod 4",
            "local": "(1-p^(-s))^(-1)(1-chi4(p)p^(-s))^(-1) equals (1-2^(-s))^(-1), (1-p^(-s))^(-2), or (1-p^(-2s))^(-1), respectively.",
            "finite_scope": "Products include every Gaussian prime ideal over each rational prime p<=cutoff. An inert norm p^2 can exceed cutoff; this is a rational-prime cutoff, not a prime-ideal-norm cutoff.",
            "global_interpretation": "The formal local factors are those of zeta(s) beta(s) and the Gaussian norm Euler product. The script tests finite identities; it does not evaluate an infinite Euler product or analytic continuation on Re(s)=1/2.",
            "norm_coefficients": "r2(m)=4 sum_(d|m) chi4(d), checked by independent finite lattice enumeration for 1<=m<=512."},
        "local_Euler_checks": local_rows,
        "exact_finite_Euler_products": exact_products,
        "finite_arithmetic_phase_checks": finite_phase_rows,
        "Gaussian_norm_checks": {"all_norms_through": norm_bound, "selected_rows": norm_rows},
        "genuine_transverse_parity_test": {
            "carrier": "g_perp=diag(-1,1,-1), determinant 1; preserves both carrier forms and commutes with the axial boost.",
            "projective_action": "(z1,z2)->(z1,-z2); the degree-three line multiplier is -1, so the actual section action is -J_perp.",
            "carried_phase": "The tangent determinant is -1. The carrier need not fix the carried determinant phase delta; shared carrier determinant 1 does not imply tangent determinant 1.",
            "kernel_decomposition": "K3(z,w)=sum_ell ((3)_ell/ell!) (z2 conjugate(w2))^ell K_(3+ell)(z1,w1)",
            "unitary_sector_embedding": "f(z1)->sqrt((3)_ell/ell!) z2^ell f(z1), from the axial degree-(3+ell) RKHS into the transverse-degree-ell sector.",
            "effective_boost": "On z2^ell f(z1), the generator is (z1^2-1)f'(z1)+(3+ell)z1 f(z1), preserving ell.",
            "shared_total_reflection": "The carrier diag(-1,-1,1) gives (-1)^ell c_(3+ell)(gamma) P in each sector's natural Mellin coordinates.",
            "multiplicity": "The ell=0 vacuum-cyclic axial sector has simple boost spectrum. The full two-variable Bergman boost is the countable direct sum over ell and has infinite spectral multiplicity.",
            "conclusion": "Even/odd transverse parity gives genuine reducing sectors for the axial group. In the fixed natural Mellin decoder, already ell=0 and ell=1 give c3(2t) and -c4(2t), different from c_R(t) and c_beta(t). This natural parity therefore does not isolate the arithmetic factors.",
            "limit": "This does not exclude other projections in the full boost commutant. The multiplicity-one projection restriction applies only to the vacuum-cyclic sector.",
            "kernel_coefficient_scope": "Exact coefficients for transverse and axial degrees 0 through 5, not a substituted proof of the full series identity.",
            "transverse_sectors": transverse_rows, "phase_comparisons": parity_phase_rows},
        "finite_operator_toy": {
            "scope": "Seven symmetric spectral points with the Euclidean norm; not a model construction of a DRK operator or arithmetic Hilbert sector.",
            "grid": grid, "reflection": "P f(t)=f(-t); S_a=M_a P",
            "two_reflections": "S_a S_b=M_(a/b), not S_(ab)",
            "geometric_reconstruction": "S_geom=M_shift M_(pi^(-2it)) S_R P S_beta",
            "reconstruction_error": operator_reconstruction_error,
            "projections": "E_plus/minus=(I+/-S_a)/2; these are reflection eigenspace projections and do not extract a Riemann factor from a Gaussian arithmetic sector.",
            "checks": operator_rows},
        "supplied_character_direct_sum": {
            "scope": "Additional C^2 character bookkeeping; not a recovered decomposition of the scalar geometric representation.",
            "operator": "D(t)=diag(c_R(t),c_beta(t)); det D(t)=c_R(t)c_beta(t)",
            "character": "C=diag(1,-1); P_R=(I+C)/2; P_beta=(I-C)/2",
            "compression": "P_R D P_R=c_R P_R and P_beta D P_beta=c_beta P_beta",
            "limits": "The character involution and direct-sum sector structure are supplied. The scalar determinant alone neither reconstructs these summands nor provides an intrinsic factor-selection projection.",
            "checks": character_rows},
        "limits": [
            "The gamma identity factors the existing geometric phase into Riemann and beta archimedean phases plus explicit elementary phases. It does not intrinsically select or remove the beta factor.",
            "The arithmetic factors require separately supplied prime/norm data; this script does not derive that data from the geometric return.",
            "No infinite Euler-product convergence is inferred from finite checks, especially from the formal finite phases on Re(s)=1/2.",
            "Unit-modulus factors and reflection projections alone do not establish coherent-section transport, a positive arithmetic quotient, self-adjoint spectral realization, or a result about zeros.",
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Write the checked JSON diagnostic snapshot")
    args = parser.parse_args()
    result = run()
    if args.write:
        target = ROOT / "checks/arithmetic-gamma-factorization-diagnostics.json"
        target.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['status']}: {result['total_checks']} checks; "
          f"max gamma reconstruction error "
          f"{max(row['geometric_reconstruction_error'] for row in result['archimedean_phase_checks']):.3g}.")
