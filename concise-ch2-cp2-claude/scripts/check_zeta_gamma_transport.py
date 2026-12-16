#!/usr/bin/env python3
"""Floating diagnostics for a zeta gamma-phase multiplier on the CH2 boost sector.

c(g)=pi^(i g) Gamma(1/4-i g/2)/Gamma(1/4+i g/2).
The boost vacuum measure is nu3=(1+g^2)/(4 cosh(pi g/2)) dg.
The direct insertion M_c P is tested first in vacuum-normalized cyclic
coordinates. Separately, the natural Mellin coordinates give the geometric
parity factor c3=Gamma(3/2-i g/2)/Gamma(3/2+i g/2); insertion of the target
chi factor there becomes the residual r=chi/c3 in cyclic coordinates.
These operators are unitary. A nonzero coherent-state coefficient defect tests a specific
kernel-section transport law; it is NOT a Gram/kernel-pairing defect.

All integration and Lanczos calculations are floating point with explicit
refinement diagnostics, not interval certificates or Lean proofs.
"""

import argparse
import cmath
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EULER_GAMMA = 0.5772156649015328606
LANCZOS = (
    0.99999999999980993, 676.5203681218851, -1259.1392167224028,
    771.32342877765313, -176.61502916214059, 12.507343278686905,
    -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7,
)


def log_gamma(z):
    """Complex Lanczos g=7; reflection handles Re(z)<1/2."""
    z = complex(z)
    if z.real < 0.5:
        return math.log(math.pi) - cmath.log(cmath.sin(math.pi * z)) - log_gamma(1 - z)
    z -= 1
    series = LANCZOS[0]
    for j, coefficient in enumerate(LANCZOS[1:], 1):
        series += coefficient / (z + j)
    t = z + 7.5
    return 0.5 * math.log(2 * math.pi) + (z + 0.5) * cmath.log(t) - t + cmath.log(series)


def phase_argument(gamma):
    # This branch need not be globally unwrapped; its exponential is single-valued.
    return gamma * math.log(math.pi) - 2 * log_gamma(0.25 + 0.5j * gamma).imag


def multiplier(gamma):
    return cmath.exp(1j * phase_argument(gamma))


def natural_parity_phase(gamma, p=3):
    return cmath.exp(-2j * log_gamma(p / 2 + 0.5j * gamma).imag)


def mellin_vacuum(gamma, p=3):
    normalization = 2 ** (p / 2 - 1) / math.sqrt(math.pi * math.gamma(p))
    return normalization * cmath.exp(log_gamma(p / 2 - 0.5j * gamma))


def residual_argument(gamma):
    return phase_argument(gamma) + 2 * log_gamma(1.5 + 0.5j * gamma).imag


def residual_multiplier(gamma):
    return cmath.exp(1j * residual_argument(gamma))


def density(gamma):
    return (1 + gamma * gamma) / (4 * math.cosh(math.pi * gamma / 2))


def polynomials(gamma):
    out = [1.0, gamma / math.sqrt(3)]
    for j in (1, 2):
        a_previous = math.sqrt(j * (j + 2))
        a_current = math.sqrt((j + 1) * (j + 3))
        out.append((gamma * out[-1] - a_previous * out[-2]) / a_current)
    return out


def encode(z):
    return {"real": z.real, "imag": z.imag}


class Checks:
    def __init__(self):
        self.counts = {}

    def require(self, condition, category):
        if not condition:
            raise AssertionError(category)
        self.counts[category] = self.counts.get(category, 0) + 1


def coefficients(cutoff, step, action=multiplier):
    intervals = round(cutoff / step)
    if intervals % 2 or not math.isclose(intervals * step, cutoff):
        raise ValueError("Simpson grid requires an even integral number of intervals")
    terms = [[] for _ in range(4)]
    for k in range(intervals + 1):
        gamma = k * step
        weight = 1 if k in (0, intervals) else (4 if k % 2 else 2)
        c = action(gamma)
        rho = density(gamma)
        for j, p in enumerate(polynomials(gamma)):
            # nu3 even, p_j(-g)=(-1)^j p_j(g), c(-g)=conj(c(g)).
            terms[j].append(weight * rho * p * (c.real if j % 2 == 0 else c.imag))
    return [complex(2 * step * math.fsum(values) / 3) * (1j if j % 2 else 1)
            for j, values in enumerate(terms)]


def quadrature_diagnostics(check, action):
    integrations = []
    for cutoff in (14.0, 20.0, 26.0):
        for step in (1 / 200, 1 / 400, 1 / 800):
            ds = coefficients(cutoff, step, action)
            defect = ds[0] * ds[2] - math.sqrt(2 / 3) * ds[1] ** 2
            check.require(abs(defect) > 1e-3, "coherent_section_necessary_identity_failure")
            check.require(abs(defect.imag) < 1e-14, "coherent_defect_parity")
            integrations.append({"cutoff": cutoff, "step": step,
                                 "coefficients": [encode(d) for d in ds],
                                 "coherent_defect": encode(defect),
                                 "coherent_defect_magnitude": abs(defect)})
    reference = integrations[-1]
    refinement = []
    for row in integrations:
        coefficient_error = max(abs(complex(**a) - complex(**b))
                                for a, b in zip(row["coefficients"], reference["coefficients"]))
        defect_difference = abs(row["coherent_defect"]["real"] - reference["coherent_defect"]["real"])
        check.require(coefficient_error < 5e-6, "coefficient_cutoff_mesh_stability")
        check.require(defect_difference < 2e-6, "defect_cutoff_mesh_stability")
        if row["cutoff"] >= 20:
            check.require(coefficient_error < 5e-9, "refined_coefficient_stability")
            check.require(defect_difference < 5e-10, "refined_defect_stability")
        refinement.append({"cutoff": row["cutoff"], "step": row["step"],
                           "max_coefficient_difference_from_finest": coefficient_error,
                           "defect_difference_from_finest": defect_difference})
    return {"quadrature": integrations, "refinement": refinement, "finest": reference}


def run():
    check = Checks()
    gamma_accuracy = []
    for x in (0.25, 0.5, 0.75, 1.0, 1.5, 3.0, 7.5, 12.0):
        error = abs(log_gamma(x).real - math.lgamma(x))
        check.require(error < 5e-14, "lanczos_real_lgamma")
        gamma_accuracy.append({"x": x, "log_gamma_error": error})
    for y in (0.1, 0.5, 1.0, 3.0, 8.0, 13.0):
        # Independent classical modulus identities along Re(z)=1/2 and Re(z)=1.
        half_actual = 2 * log_gamma(0.5 + 1j * y).real
        half_expected = math.log(math.pi) - math.log(math.cosh(math.pi * y))
        one_actual = 2 * log_gamma(1 + 1j * y).real
        one_expected = math.log(math.pi * y) - math.log(math.sinh(math.pi * y))
        check.require(abs(half_actual - half_expected) < 2e-13, "lanczos_complex_modulus")
        check.require(abs(one_actual - one_expected) < 2e-13, "lanczos_complex_modulus")
        z = 0.25 + 1j * y
        recurrence_error = abs(cmath.exp(log_gamma(z + 1) - log_gamma(z)) - z)
        check.require(recurrence_error < 1e-13 * max(1, abs(z)), "lanczos_complex_recurrence")
        gamma_accuracy.append({"imaginary_argument": y,
                               "half_line_log_modulus_error": abs(half_actual - half_expected),
                               "one_line_log_modulus_error": abs(one_actual - one_expected),
                               "recurrence_error": recurrence_error})

    algebra = []
    slope = math.log(math.pi) + EULER_GAMMA + math.pi / 2 + 3 * math.log(2)
    for gamma in (0.0, 0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0):
        c = multiplier(gamma)
        inverse_product = c * multiplier(-gamma)
        test_value = complex(1 + gamma * gamma, 0.3 * gamma - 0.2)
        check.require(abs(abs(c) - 1) < 3e-15, "multiplier_unit_modulus")
        check.require(abs(inverse_product - 1) < 3e-14, "phase_reflection_cancellation")
        check.require(abs(inverse_product * test_value - test_value) < 3e-12, "S_chi_involution_probe")
        check.require(abs(multiplier(-gamma) - c.conjugate()) < 3e-14, "multiplier_parity")
        algebra.append({"gamma": gamma, "c": encode(c), "unit_modulus_error": abs(abs(c) - 1),
                        "inverse_product_error": abs(inverse_product - 1),
                        "difference_from_geometric_reflection_multiplier_one": abs(c - 1),
                        "difference_from_best_linear_phase": abs(c - cmath.exp(1j * slope * gamma))})
    for exponent in (4, 6):
        check.require(abs(multiplier(1.0) ** exponent - 1) > 0.1, "multiplier_not_fourth_or_sixth_return")

    derivative_rows = []
    for h in (0.01, 0.005, 0.0025):
        numeric_slope = (phase_argument(h) - phase_argument(-h)) / (2 * h)
        cubic_quotient = (phase_argument(h) - slope * h) / h ** 3
        check.require(abs(numeric_slope - slope) < 6 * h * h, "phase_slope_second_order")
        derivative_rows.append({"step": h, "numeric_slope": numeric_slope,
                                "slope_error": abs(numeric_slope - slope),
                                "cubic_residual_over_h_cubed": cubic_quotient})
    check.require(algebra[4]["difference_from_best_linear_phase"] > 0.1,
                  "phase_not_linear_boost_time")

    direct_cyclic = quadrature_diagnostics(check, multiplier)
    direct_cyclic["coordinate_scope"] = "Direct chi insertion in vacuum-normalized cyclic coordinates."
    mellin_checks = []
    for gamma in (0.0, 0.1, 0.5, 1.0, 2.0, 4.0, 8.0, 13.0, 26.0):
        v = mellin_vacuum(gamma)
        v_reflected = mellin_vacuum(-gamma)
        geometric = natural_parity_phase(gamma)
        residual = residual_multiplier(gamma)
        density_relative_error = abs(abs(v) ** 2 / density(gamma) - 1)
        vacuum_parity_error = abs(geometric * v_reflected / v - 1)
        conjugated_target_error = abs(multiplier(gamma) * v_reflected / v - residual)
        check.require(density_relative_error < 3e-13, "mellin_vacuum_density")
        check.require(vacuum_parity_error < 5e-14, "geometric_mellin_parity_fixes_vacuum")
        check.require(conjugated_target_error < 5e-14, "mellin_target_conjugates_to_residual")
        check.require(abs(residual - multiplier(gamma) / geometric) < 5e-14,
                      "residual_multiplier_ratio")
        check.require(abs(residual * residual_multiplier(-gamma) - 1) < 5e-14,
                      "residual_reflection_involution")
        mellin_checks.append({"gamma": gamma, "vacuum": encode(v),
                              "natural_parity_multiplier": encode(geometric),
                              "residual_multiplier": encode(residual),
                              "density_relative_error": density_relative_error,
                              "geometric_vacuum_parity_error": vacuum_parity_error,
                              "target_conjugation_error": conjugated_target_error})
    residual_slope = slope + 2 - EULER_GAMMA - 2 * math.log(2)
    # zeta(3) is evaluated by its positive Dirichlet series plus the average
    # of the upper/lower integral tail bounds. Omitted-series uncertainty is
    # <5.1e-16, separately from floating-point rounding.
    zeta_cutoff = 100000
    zeta3 = math.fsum(n ** -3 for n in range(1, zeta_cutoff + 1)) + (
        zeta_cutoff ** -2 + (zeta_cutoff + 1) ** -2) / 4
    residual_third = -10.5 * zeta3 - math.pi ** 3 / 2 - 4
    residual_derivatives = []
    for h in (0.01, 0.005, 0.0025, 0.00125):
        third_estimate = 6 * (residual_argument(h) - residual_slope * h) / h ** 3
        error = abs(third_estimate - residual_third)
        check.require(error < 100 * h ** 2, "residual_phase_cubic_refinement")
        residual_derivatives.append({"step": h, "third_derivative_estimate": third_estimate,
                                     "absolute_error": error})
    residual_diagnostic = quadrature_diagnostics(check, residual_multiplier)
    residual_diagnostic.update({
        "coordinate_scope": "Target chi inserted in natural Mellin coordinates; r=chi/c3 acts in the vacuum-normalized cyclic coordinates.",
        "formula": "r(gamma)=chi(gamma)/c3(gamma)",
        "natural_parity": "c3(gamma)=Gamma(3/2-i gamma/2)/Gamma(3/2+i gamma/2)",
        "mellin_vacuum": "v_p=2^(p/2-1) Gamma(p/2-i gamma/2)/sqrt(pi Gamma(p)), p=3",
        "mellin_identity_checks": mellin_checks, "phase_slope_at_zero": residual_slope,
        "phase_third_derivative_formula": "(psi''(1/4)-psi''(3/2))/4=-10.5*zeta(3)-pi^3/2-4",
        "phase_third_derivative": residual_third, "phase_derivative_diagnostics": residual_derivatives})
    return {"status": "passed", "total_checks": sum(check.counts.values()), "counts": check.counts,
            "scope": "Floating Lanczos/Simpson refinement diagnostics, not an interval-certified or Lean proof.",
            "multiplier": "c(gamma)=pi^(i gamma) Gamma(1/4-i gamma/2)/Gamma(1/4+i gamma/2)",
            "measure": "nu3(gamma)=(1+gamma^2)/(4 cosh(pi gamma/2))",
            "basis": "f_j=(-i)^j sqrt((3)_j/j!) z^j; real orthonormal p_j with a_j=sqrt((j+1)(j+3))",
            "coherent_necessary_identity": "d0*d2-sqrt(2/3)*d1^2=0 for any scaled axial kernel section",
            "lanczos_accuracy": gamma_accuracy, "phase_algebra": algebra,
            "phase_slope_at_zero": slope, "phase_derivative_diagnostics": derivative_rows,
            "direct_cyclic_insertion": direct_cyclic,
            "natural_mellin_comparison": residual_diagnostic,
            "quadrature": direct_cyclic["quadrature"], "refinement": direct_cyclic["refinement"],
            "finest": direct_cyclic["finest"],
            "power_defects_at_gamma_one": {str(k): abs(multiplier(1.0) ** k - 1) for k in (4, 6)},
            "conclusions": [
                "M_c is a unit-modulus spectral multiplier; S_chi=M_c P squares to the identity.",
                "The vacuum is fixed by P, so M_c vacuum and S_chi vacuum have the same computed coefficients.",
                "The stable nonzero coefficient defect excludes a scaled kernel-section image for this vacuum probe.",
                "This failure concerns coherent-label transport, not Gram preservation: both spectral actions are unitary.",
                "The nonlinear gamma phase differs from both the canonical reflection multiplier one and a fixed boost-time phase.",
                "In natural Mellin coordinates the geometric parity already has the c3 gamma factor and fixes its Mellin vacuum.",
                "The target chi comparison therefore uses residual chi/c3; its vacuum coefficient defect is tested separately.",
                "No full-sector DRK identification or Riemann-zero spectral conclusion is asserted."]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, default=ROOT / "checks/zeta-gamma-transport-diagnostics.json")
    args = parser.parse_args()
    result = run()
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['total_checks']} floating gamma-transport diagnostics.")
    print(f"Direct cyclic chi coefficient defect: {result['finest']['coherent_defect']['real']:.12g}")
    residual = result["natural_mellin_comparison"]
    print(f"Natural Mellin residual chi/c3 coefficient defect: {residual['finest']['coherent_defect']['real']:.12g}")
    print("Spectral Gram pairing is preserved; the vacuum does not follow the coherent-section transport law.")
    print(f"Report: {args.json.resolve()}")


if __name__ == "__main__":
    main()
