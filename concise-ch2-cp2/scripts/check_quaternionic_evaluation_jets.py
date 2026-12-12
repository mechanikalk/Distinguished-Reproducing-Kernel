#!/usr/bin/env python3
"""Exact real first jets of the four existing quaternionic cubic evaluators.

Uses the SAME polynomial F_a(q)=P_a Sym^3(R(q)), symmetric-tensor metric,
and origin evaluation as check_quaternionic_mixed_sectors.py. No measure or
beta-integral input is used: all derivatives are extracted from the actual
finite polynomials in z,w,conjugate(z),conjugate(w).

Irrational normalization factors are retained through exact rational
similarities, not discarded. A full value Gram J_d J_e* is distinct from
the scalar normalized trace and from the full carrier projector derivative.
This is a finite arithmetic certificate, not a Lean proof or full DRK pass.
"""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import platform

import check_quaternionic_mixed_sectors as sectors
import check_quaternionic_symmetric_cube as cubic


ROOT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class GQ:
    """Gaussian rationals; no floating point enters the certificate."""

    re: Fraction = Fraction(0)
    im: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "re", Fraction(self.re))
        object.__setattr__(self, "im", Fraction(self.im))

    def __add__(self, other):
        other = gaussian(other)
        return GQ(self.re + other.re, self.im + other.im)

    __radd__ = __add__

    def __neg__(self):
        return GQ(-self.re, -self.im)

    def __sub__(self, other):
        return self + -gaussian(other)

    def __mul__(self, other):
        other = gaussian(other)
        return GQ(self.re * other.re - self.im * other.im,
                  self.re * other.im + self.im * other.re)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = gaussian(other)
        norm = other.re**2 + other.im**2
        if norm == 0:
            raise ZeroDivisionError("zero Gaussian rational")
        return self * GQ(other.re / norm, -other.im / norm)

    def __pow__(self, exponent):
        if exponent < 0:
            return (GQ(1) / self)**(-exponent)
        result = GQ(1)
        for _ in range(exponent):
            result = result * self
        return result

    def conjugate(self):
        return GQ(self.re, -self.im)

    def json(self):
        return {"real": str(self.re), "imaginary": str(self.im)}


def gaussian(value):
    return value if isinstance(value, GQ) else GQ(value)


ZERO, ONE, I = GQ(), GQ(1), GQ(0, 1)
DIRECTIONS = {
    "1": (ONE, ZERO, ONE, ZERO),
    "i": (I, ZERO, -I, ZERO),
    "j": (ZERO, ONE, ZERO, ONE),
    "k": (ZERO, I, ZERO, -I),
}

# Independent 2x2 quaternion-matrix directions. These supply the tensor
# generator control without extracting coefficients from the F polynomials.
FUNDAMENTAL_DIRECTIONS = {
    "1": [[ONE, ZERO], [ZERO, ONE]],
    "i": [[I, ZERO], [ZERO, -I]],
    "j": [[ZERO, ONE], [-ONE, ZERO]],
    "k": [[ZERO, I], [I, ZERO]],
}


def tensor_generator_entry(beta, alpha, direction):
    """Derivative of x^beta under I+tL: sum beta_i L_ij x^(beta-e_i+e_j)."""
    matrix = FUNDAMENTAL_DIRECTIONS[direction]
    horizontal = [[ZERO] * 4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            horizontal[i][j + 2] = matrix[i][j]
            horizontal[i + 2][j] = -matrix[j][i].conjugate()
    result = ZERO
    for i in range(4):
        if beta[i] == 0:
            continue
        for j in range(4):
            target = list(beta)
            target[i] -= 1
            target[j] += 1
            if tuple(target) == alpha:
                result += beta[i] * horizontal[i][j]
    return result


def along_axis(polynomial, direction):
    """Exact substitution q=t*direction, with t a REAL indeterminate."""
    result = defaultdict(GQ)
    for exponent, coefficient in polynomial.items():
        value = GQ(coefficient)
        for coordinate, power in zip(DIRECTIONS[direction], exponent):
            value *= coordinate**power
        result[sum(exponent)] += value
    return {power: value for power, value in result.items() if value != ZERO}


def multiply_polynomials(left, right):
    result = defaultdict(GQ)
    for a, x in left.items():
        for b, y in right.items():
            result[a + b] += x * y
    return {power: value for power, value in result.items() if value != ZERO}


def add_polynomials(*polynomials):
    result = defaultdict(GQ)
    for polynomial in polynomials:
        for power, value in polynomial.items():
            result[power] += value
    return {power: value for power, value in result.items() if value != ZERO}


def scale_polynomial(scalar, polynomial):
    return {power: gaussian(scalar) * value for power, value in polynomial.items()
            if gaussian(scalar) * value != ZERO}


def conjugate_polynomial(polynomial):
    return {power: value.conjugate() for power, value in polynomial.items()}


def polynomial_power(polynomial, exponent):
    result = {0: ONE}
    for _ in range(exponent):
        result = multiply_polynomials(result, polynomial)
    return result


def spatial_derivative_on_real_axis(polynomial, direction):
    """D_direction P at q=t, computed by formal partial differentiation."""
    result = defaultdict(GQ)
    for exponent, coefficient in polynomial.items():
        for slot, power in enumerate(exponent):
            if power == 0:
                continue
            reduced = list(exponent)
            reduced[slot] -= 1
            # At the real basepoint z=zb=t and w=wb=0.
            if reduced[1] == 0 and reduced[3] == 0:
                result[sum(reduced)] += coefficient * power * DIRECTIONS[direction][slot]
    return {power: value for power, value in result.items() if value != ZERO}


def polynomial_gram(left, right, row_weight, column_weight):
    """Exact similarity of normalized left * right*, in value coordinates."""
    return [[scale_polynomial(row_weight[l], add_polynomials(*(
        scale_polynomial(Fraction(1, column_weight[a]), multiply_polynomials(
            left[k][a], conjugate_polynomial(right[l][a])))
        for a in range(len(column_weight))))) for l in range(len(right))]
        for k in range(len(left))]


def polynomial_matmul(left, right):
    return [[add_polynomials(*(multiply_polynomials(x, right[k][j])
                              for k, x in enumerate(row)))
             for j in range(len(right[0]))] for row in left]


def polynomial_json(polynomial):
    return {str(power): value.json() for power, value in sorted(polynomial.items())}


def identity(n):
    return [[ONE if a == b else ZERO for b in range(n)] for a in range(n)]


def matmul(left, right):
    return [[sum((x * right[k][j] for k, x in enumerate(row)), ZERO)
             for j in range(len(right[0]))] for row in left]


def trace(matrix):
    return sum((row[k] for k, row in enumerate(matrix)), ZERO)


def characteristic_polynomial(matrix):
    """Faddeev-LeVerrier, exact: descending coefficients of det(lambda I-M)."""
    n = len(matrix)
    previous = identity(n)
    coefficients = [ONE]
    for k in range(1, n + 1):
        current = matmul(matrix, previous)
        coefficient = -trace(current) / k
        coefficients.append(coefficient)
        previous = [[value + (coefficient if i == j else ZERO)
                     for j, value in enumerate(row)] for i, row in enumerate(current)]
    return coefficients


def root_polynomial(roots):
    coefficients = [ONE]
    for root in roots:
        result = [ZERO] * (len(coefficients) + 1)
        for k, coefficient in enumerate(coefficients):
            result[k] += coefficient
            result[k + 1] += -coefficient * root
        coefficients = result
    return coefficients


def matrix_json(matrix):
    return [[value.json() for value in row] for row in matrix]


def run():
    counts = defaultdict(int)

    def require(condition, category):
        if not condition:
            raise AssertionError(category)
        counts[category] += 1

    # Controls for the exact complex arithmetic and the characteristic routine.
    require(I * I == GQ(-1), "gaussian_arithmetic_control")
    require(characteristic_polynomial([[GQ(1), I], [-I, GQ(1)]]) ==
            root_polynomial([0, 2]), "characteristic_polynomial_control")
    require(characteristic_polynomial([[I, ZERO], [ZERO, -I]]) ==
            [ONE, ZERO, ONE], "nonreal_eigenvalue_control")

    columns = [alpha for alpha in product(range(4), repeat=4) if sum(alpha) == 3]
    column_weight = [cubic.multinomial(alpha) for alpha in columns]
    reports = []
    for degree in range(4):
        betas, rows = sectors.sector_coefficients(degree, columns)
        dimension = len(betas)
        row_weight = [cubic.multinomial(beta) for beta in betas]
        origin = [[GQ(row[alpha].get((0, 0, 0, 0), 0))
                   for alpha in columns] for row in rows]
        require(origin == [[ONE if beta == alpha else ZERO for alpha in columns]
                           for beta in betas], "actual_origin_evaluation")
        jets = {
            direction: [[along_axis(row[alpha], direction).get(1, ZERO)
                         for alpha in columns] for row in rows]
            for direction in DIRECTIONS
        }
        for direction, jet in jets.items():
            for k, beta in enumerate(betas):
                for a, alpha in enumerate(columns):
                    require(jet[k][a] == tensor_generator_entry(beta, alpha, direction),
                            "independent_symmetric_tensor_generator_entry")

        # J = sqrt(D_row) J_raw invsqrt(D_col).  Conjugating J_d J_e*
        # by invsqrt(D_row) gives the EXACT rational matrix below.
        value_grams = {}
        for d, left in jets.items():
            for e, right in jets.items():
                gram = [[sum((left[k][a] * right[l][a].conjugate() /
                              column_weight[a] for a in range(20)), ZERO) * row_weight[l]
                         for l in range(dimension)] for k in range(dimension)]
                value_grams[d, e] = gram
                # Normalized horizontality uses the same diagonal factors;
                # each raw entry is zero, so this tests J_d F(0)*=0 exactly.
                if d == e:
                    for k in range(dimension):
                        for l in range(dimension):
                            require(sum((left[k][a] * origin[l][a].conjugate() /
                                         column_weight[a] for a in range(20)), ZERO) == ZERO,
                                    "actual_jet_horizontality_entry")

        expected_metric = Fraction(3 if degree in (0, 3) else 5)
        spectra = {}
        for direction in DIRECTIONS:
            gram = value_grams[direction, direction]
            expected_roots = [3] * 4 if degree in (0, 3) else [1] * 2 + [7] * 4
            require(characteristic_polynomial(gram) == root_polynomial(expected_roots),
                    "actual_value_gram_characteristic_polynomial")
            if degree in (0, 3):
                require(gram == [[GQ(3) if k == l else ZERO for l in range(dimension)]
                                 for k in range(dimension)], "pure_value_gram_three_identity")
            else:
                require(gram != [[GQ(5) if k == l else ZERO for l in range(dimension)]
                                 for k in range(dimension)], "mixed_value_gram_not_its_trace")
            spectra[direction] = {"eigenvalues_with_multiplicity": expected_roots,
                                  "characteristic_coefficients_descending":
                                      [value.json() for value in characteristic_polynomial(gram)]}

        # P(q)=F(q)*F(q)/(1+|q|^2)^3.  In carrier coordinates conjugated
        # by sqrt(D_col), P'_d=(F0_raw* D_row J_d_raw + J_d_raw* D_row F0_raw)/D_col.
        # The derivative of the denominator at0 is ZERO, so no term is omitted.
        projector_jets = {}
        for direction, jet in jets.items():
            projector_jets[direction] = [[sum((row_weight[k] * (
                origin[k][a].conjugate() * jet[k][b] +
                jet[k][a].conjugate() * origin[k][b])
                for k in range(dimension)), ZERO) / column_weight[b]
                for b in range(20)] for a in range(20)]

        metric = []
        for d in DIRECTIONS:
            metric_row = []
            for e in DIRECTIONS:
                gram_trace = trace(value_grams[d, e]) / dimension
                projector_metric = trace(matmul(projector_jets[d], projector_jets[e])) / (2 * dimension)
                expected = GQ(expected_metric if d == e else 0)
                require(gram_trace == expected, "normalized_trace_metric_entry")
                require(projector_metric == GQ(gram_trace.re), "actual_projector_jet_metric_entry")
                metric_row.append(gram_trace.json())
            metric.append(metric_row)

        # Exact full projector overlap with the origin, not merely its jet.
        # Tr(P(t)P(0))/d = sum_{beta,gamma in sector}|F(t)_{beta,gamma}|^2 / (d(1+t^2)^3).
        overlaps = {}
        for direction in DIRECTIONS:
            numerator = defaultdict(GQ)
            for k, row in enumerate(rows):
                for gamma in betas:
                    polynomial = along_axis(row[gamma], direction)
                    square = multiply_polynomials(polynomial, {
                        power: value.conjugate() for power, value in polynomial.items()})
                    weight = Fraction(row_weight[k], cubic.multinomial(gamma) * dimension)
                    for power, value in square.items():
                        numerator[power] += weight * value
            numerator = {power: value for power, value in numerator.items() if value != ZERO}
            expected_numerator = {0: ONE} if degree in (0, 3) else {
                0: ONE, 2: GQ(-2), 4: GQ(3)}
            require(numerator == expected_numerator, "actual_projector_overlap_numerator")
            # Exact Taylor coefficient: N(t)/(1+t²)^3 has t² coefficient N2-3N0.
            coefficient_two = numerator.get(2, ZERO) - 3 * numerator[0]
            require(coefficient_two == GQ(-expected_metric), "overlap_second_order_matches_jet_metric")
            overlaps[direction] = {"numerator_coefficients": {
                str(power): value.json() for power, value in sorted(numerator.items())},
                "denominator": "(1+t^2)^3", "t_squared_coefficient": coefficient_two.json()}

        # The full four-direction metric at an ARBITRARY real base q=t.
        # All derivatives are computed from the same actual F polynomials.
        # E=D^(-3/2)F, P=E*E, H_d=(D_d E)(I-P).
        # F(I-P)=0 cancels the derivative of the scalar normalization, giving
        # H_d H_e*=[D^3 F'_d F'_e*-(F'_d F*)(F F'_e*)]/D^6.
        radial = {0: ONE, 2: ONE}
        radial_three = polynomial_power(radial, 3)
        radial_four = polynomial_power(radial, 4)
        axis_values = [[along_axis(row[alpha], "1") for alpha in columns] for row in rows]
        axis_derivatives = {d: [[spatial_derivative_on_real_axis(row[alpha], d)
                                for alpha in columns] for row in rows] for d in DIRECTIONS}
        for k, row in enumerate(axis_values):
            for a, polynomial in enumerate(row):
                ordinary_derivative = {power - 1: power * value for power, value in polynomial.items()
                                       if power > 0 and value != ZERO}
                require(axis_derivatives["1"][k][a] == ordinary_derivative,
                        "independent_real_axis_polynomial_derivative_entry")
        coisometry = polynomial_gram(axis_values, axis_values, row_weight, column_weight)
        for k in range(dimension):
            for l in range(dimension):
                require(coisometry[k][l] == (radial_three if k == l else {}),
                        "same_axis_evaluation_coisometry_entry")
        forward = {d: polynomial_gram(derivative, axis_values, row_weight, column_weight)
                   for d, derivative in axis_derivatives.items()}
        backward = {d: polynomial_gram(axis_values, derivative, row_weight, column_weight)
                    for d, derivative in axis_derivatives.items()}
        axis_metric = {}
        for d in DIRECTIONS:
            for e in DIRECTIONS:
                differentiated = polynomial_gram(axis_derivatives[d], axis_derivatives[e],
                                                 row_weight, column_weight)
                correction = polynomial_matmul(forward[d], backward[e])
                numerator = [[add_polynomials(
                    multiply_polynomials(radial_three, differentiated[k][l]),
                    scale_polynomial(-1, correction[k][l]))
                    for l in range(dimension)] for k in range(dimension)]
                traced = scale_polynomial(Fraction(1, dimension),
                                          add_polynomials(*(numerator[k][k]
                                                            for k in range(dimension))))
                expected_trace = scale_polynomial(expected_metric if d == e else 0, radial_four)
                require(traced == expected_trace, "arbitrary_real_base_horizontal_trace_metric")
                # At t=0 this independently computed horizontal Gram returns
                # the entire original operator, not just its trace.
                for k in range(dimension):
                    for l in range(dimension):
                        require(numerator[k][l].get(0, ZERO) == value_grams[d, e][k][l],
                                "arbitrary_base_gram_origin_consistency")
                axis_metric[d + "," + e] = {
                    "normalized_horizontal_trace_numerator": polynomial_json(traced),
                    "denominator": "(1+t^2)^6",
                    "simplified_metric": f"{expected_metric if d == e else 0}/(1+t^2)^2",
                }

        reports.append({
            "first_block_degree": degree, "second_block_degree": 3-degree,
            "value_dimension": dimension, "value_monomials": [list(beta) for beta in betas],
            "raw_first_jets": {d: matrix_json(jet) for d, jet in jets.items()},
            "normalization": "J_d=sqrt(D_row) J_raw_d invsqrt(D_col), with D=multinomial weights",
            "value_gram_similarity": "stored matrix = invsqrt(D_row) (J_d J_e*) sqrt(D_row)",
            "full_value_gram_matrices": {d + "," + e: matrix_json(gram)
                                         for (d, e), gram in value_grams.items()},
            "value_gram_spectra": spectra,
            "normalized_trace_metric": metric,
            "metric_convention": "g_de=Re Tr(J_d J_e*)/d=Tr(P'_d P'_e)/(2d)",
            "projector_overlap_with_origin": overlaps,
            "arbitrary_real_base_metric": axis_metric,
            "horizontal_derivative_formula": "H_d=(D_d(F/D^(3/2)))(I-P), H_d H_e*=(D^3 F'_d F'_e*-(F'_d F*)(F F'_e*))/D^6",
        })

    volume_ratio = (Fraction(5, 3))**2
    require(volume_ratio == Fraction(25, 9), "same_trace_metric_four_real_dimensional_volume_ratio")
    return {
        "status": "all four actual evaluation jet and projector metric calculations passed",
        "total_checks": sum(counts.values()), "counts": dict(counts),
        "provenance": {
            "python": platform.python_version(),
            "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "mixed_sector_utility_sha256": hashlib.sha256(Path(sectors.__file__).read_bytes()).hexdigest(),
            "cubic_utility_sha256": hashlib.sha256(Path(cubic.__file__).read_bytes()).hexdigest(),
            "arithmetic": "Gaussian rationals and exact polynomial coefficients; no floating point",
            "analytic_moment_input": "NONE; imported beta-moment functions are not called",
        },
        "construction": {
            "same_evaluation": "F_a(q)=P_a Sym^3([[I2,M(q)],[-M(q)*,I2]])",
            "quaternion_matrix": "M(q)=[[z,w],[-conjugate(w),conjugate(z)]]",
            "same_carrier": "Sym^3(C^4), dimension20, normalized symmetric tensor metric",
            "spatial_directions_in_order": list(DIRECTIONS),
            "section_monomials": [list(alpha) for alpha in columns],
            "projector": "P(q)=F(q)*F(q)/(1+|q|^2)^3, since F(q)F(q)*=(1+|q|^2)^3 I",
            "prior_diagonal_evidence": "Full polynomial diagonal identity is checked in the frozen mixed-sector certificate",
        },
        "sectors": reports,
        "traced_metric_volume_comparison": {
            "real_base_dimension": 4,
            "mixed_to_pure_metric_factor": "5/3",
            "mixed_to_pure_volume_factor": str(volume_ratio),
            "scope": "Volume for the explicitly calculated normalized-trace projector metric; identifying this with a datum's maintained metric remains a source obligation",
        },
        "conclusion": "Pure value Grams are3I4; mixed value Grams have eigenvalues1 (twice) and7 (four times). Their normalized traced base metrics are respectively3I4 and5I4 at0, and3/(1+t^2)^2 I4 versus5/(1+t^2)^2 I4 at arbitrary real baseq=t, despite identical cubic diagonal scale. All first jets are horizontal at the actual origin quotient.",
        "limitations": [
            "Exact finite arithmetic certificate, not a Lean theorem or analytic reproducing integral.",
            "The full value Gram is not replaced by its scalar trace; the mixed Gram is not5I6.",
            "This tests the existing four evaluators; no exhaustive classification of candidate values or isotropy representations is asserted.",
            "No full recursive reproductive closure or noncompact continuation is supplied.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "checks/quaternionic-evaluation-jets-diagnostics.json")
    args = parser.parse_args()
    result = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['total_checks']} exact evaluation jet, full Gram, and projector checks")
    print(f"Report: {args.output}")


if __name__ == "__main__":
    main()
