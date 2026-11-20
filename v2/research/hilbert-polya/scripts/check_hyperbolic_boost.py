#!/usr/bin/env python3
"""Reproducible geometric-component tests of a CH^n boost and compact dual.

These tests do NOT identify a DRK successor, prove dimension selection, construct
an RKHS/boundary intertwiner, or establish an arithmetic/Riemann trace formula.
Exact tests use Gaussian rationals from the existing standard-library helpers.
Numerical finite differences are separate diagnostics, not Lean certificates.

Conventions: overlap(z,w) = sum z_i conjugate(w_i), p=n+1, and
K_-(z,w)=(1-overlap(z,w))^(-p).  The boost mixes coordinate 0 and the
last homogeneous coordinate.  Its section action is the weighted inverse
pullback U_t f(z)=d_{-t}(z)^(-p) f(g_{-t}z).
"""

import argparse
from fractions import Fraction as Q
import json
import math
from pathlib import Path

from exact_gaussian_helpers import ONE, ZERO, add, conj, determinant, div, mul, neg, scale
from exact_gaussian_helpers import dagger, fractional_action, identity, matmul, points, power, total


def real(x):
    return (Q(x), Q(0))


def overlap(z, w):
    return total(mul(a, conj(b)) for a, b in zip(z, w))


def kernel(z, w, compact=False):
    sign = 1 if compact else -1
    base = add(ONE, scale(sign, overlap(z, w)))
    return power(base, sign * (len(z) + 1))


def hyperbolic(n, r):
    """r=tanh(t/2): c=cosh(t), s=sinh(t), all rational for rational r."""
    c, s = (1 + r * r) / (1 - r * r), 2 * r / (1 - r * r)
    g = identity(n + 1)
    g[0][0] = g[n][n] = real(c)
    g[0][n] = g[n][0] = real(s)
    return g, c, s


def compact_rotation(n, r):
    """r=tan(theta/2): block [[cos(theta), i sin(theta)], ...]."""
    c, s = (1 - r * r) / (1 + r * r), 2 * r / (1 + r * r)
    g = identity(n + 1)
    g[0][0] = g[n][n] = real(c)
    g[0][n] = g[n][0] = (Q(0), s)
    return g


def frame_regeneration(check, n, g, signature, context):
    """Same-frame reconstruction using J-unitary inverse, not its dagger."""
    second_boost, _, _ = hyperbolic(n, Q(1, 4))
    # Move this auxiliary boost to a different plane, so the carried frame
    # does not commute with the return's fixed intrinsic mixing block.
    swap = identity(n + 1)
    swap[0][0] = swap[1][1] = ZERO
    swap[0][1] = swap[1][0] = ONE
    second_boost = matmul(matmul(swap, second_boost), swap)
    phase = (Q(3, 5), Q(4, 5))
    phases = identity(n + 1)
    # The frame determinant is the carried nontrivial phase delta; the
    # transport determinant remains one. These must not be conflated.
    phases[0][0] = phase
    frame = matmul(phases, second_boost)
    inverse = matmul(matmul(signature, dagger(frame)), signature)
    check.require(inverse != dagger(frame), "exact_frame_inverse_not_dagger", context)
    check.require(matmul(frame, inverse) == identity(n + 1), "exact_frame_inverse", context)
    intrinsic = [[ZERO for _ in range(n + 1)] for _ in range(n + 1)]
    intrinsic[0][n] = intrinsic[n][0] = ONE
    generated = matmul(matmul(frame, intrinsic), inverse)
    flow = matmul(matmul(frame, g), inverse)
    check.require(determinant(flow) == ONE, "exact_generated_transport_determinant", context)
    produced = matmul(flow, frame)
    check.require(produced == matmul(frame, g), "exact_frame_update", context)
    produced_inverse = matmul(matmul(signature, dagger(produced)), signature)
    regenerated = matmul(matmul(produced, intrinsic), produced_inverse)
    check.require(regenerated == generated, "exact_frame_generator_regeneration", context)
    regenerated_flow = matmul(matmul(produced, g), produced_inverse)
    check.require(regenerated_flow == flow, "exact_frame_flow_regeneration", context)
    check.require(determinant(produced) == determinant(frame) == phase,
                  "exact_frame_volume_transport", context)
    check.require(matmul(matmul(dagger(produced), signature), produced) == signature,
                  "exact_produced_frame_form", context)


def cayley(z):
    denominator = add(ONE, neg(z[0]))
    return (div(add(ONE, z[0]), denominator),
            [div(x, denominator) for x in z[1:]])


def inverse_cayley(h, xi):
    denominator = add(h, ONE)
    return [div(add(h, neg(ONE)), denominator),
            *[div(scale(2, x), denominator) for x in xi]]


class Checks:
    def __init__(self):
        self.counts = {}

    def require(self, condition, category, context):
        # Explicit checks remain active even when Python runs with -O.
        if not condition:
            raise AssertionError(f"{category}: {context}")
        self.counts[category] = self.counts.get(category, 0) + 1


def exact_checks(check):
    for n in (2, 3, 4):
        p = n + 1
        signature = identity(n + 1)
        signature[n][n] = real(-1)
        zs = points(n)
        for r in (Q(1, 5), Q(-1, 3), Q(2, 5)):
            g, c, s = hyperbolic(n, r)
            inverse, _, _ = hyperbolic(n, -r)
            context = f"n={n}, r={r}"
            check.require(c * c - s * s == 1, "exact_hyperbolic_block", context)
            check.require(determinant(g) == ONE, "exact_carrier_determinant", context)
            check.require(matmul(matmul(dagger(g), signature), g) == signature,
                          "exact_indefinite_form", context)
            check.require(matmul(inverse, g) == identity(n + 1), "exact_inverse", context)
            check.require(matmul(dagger(g), g) != identity(n + 1),
                          "expected_positive_form_failure", context)
            frame_regeneration(check, n, g, signature, context)
            r2 = Q(1, 7)
            g2, _, _ = hyperbolic(n, r2)
            joined, _, _ = hyperbolic(n, (r + r2) / (1 + r * r2))
            check.require(matmul(g, g2) == joined, "exact_carrier_composition", context)
            transformed = [fractional_action(g, z) for z in zs]
            for z, (gz, dz, jacobian) in zip(zs, transformed):
                check.require(overlap(gz, gz)[0] < 1, "exact_ball_preservation", context)
                check.require(jacobian == power(dz, -p), "exact_holomorphic_jacobian", context)
                # The real Jacobian is |det_C Dg|^2; the section multiplier has
                # the corresponding half-density factor for ball Lebesgue measure.
                check.require(mul(jacobian, conj(jacobian)) ==
                              power(mul(dz, conj(dz)), -p),
                              "exact_bulk_measure_factor", context)
                g2z = fractional_action(g2, z)[0]
                check.require(fractional_action(g, g2z)[0] ==
                              fractional_action(joined, z)[0],
                              "exact_projective_composition", context)
                h, xi = cayley(z)
                hg, xig = cayley(gz)
                lam = c + s
                check.require(hg == scale(lam * lam, h) and
                              xig == [scale(lam, x) for x in xi],
                              "exact_cayley_dilation", context)
                for w, (gw, dw, _) in zip(zs, transformed):
                    dzdw = mul(dz, conj(dw))
                    check.require(kernel(gz, gw) == mul(power(dzdw, p), kernel(z, w)),
                                  "exact_raw_kernel_covariance", context)
                    # <k_z,k_w>=K(z,w), first argument conjugate-linear.
                    az, aw = power(conj(dz), -p), power(conj(dw), -p)
                    check.require(mul(mul(conj(az), aw), kernel(gz, gw)) == kernel(z, w),
                                  "exact_weighted_section_gram", context)
                    iz, dinverse, _ = fractional_action(inverse, z)
                    pullback = mul(power(dinverse, -p), kernel(iz, w))
                    image_section = mul(aw, kernel(z, gw))
                    check.require(pullback == image_section,
                                  "exact_section_pullback_law", context)
            origin = [ZERO] * n
            moved_origin = fractional_action(g, origin)[0]
            raw = kernel(moved_origin, moved_origin)
            check.require(raw == real(c ** (2 * p)) and raw != ONE,
                          "expected_raw_origin_mismatch", context)
            back_origin, dback, _ = fractional_action(inverse, origin)
            vacuum_coefficient = mul(power(dback, -p), kernel(back_origin, origin))
            check.require(vacuum_coefficient == real(c ** (-p)),
                          "exact_vacuum_matrix_coefficient", context)
            # Check boundary coordinates themselves, rather than infer them
            # solely from interior test points. Re(h)=||xi||^2 is the boundary.
            xi = [(Q(j + 1, 8 * n), Q(1, 9 * n)) for j in range(n - 1)]
            h = (overlap(xi, xi)[0], Q(2, 7))
            boundary = inverse_cayley(h, xi)
            check.require(overlap(boundary, boundary) == ONE,
                          "exact_cayley_boundary", context)
            hb, xib = cayley(fractional_action(g, boundary)[0])
            check.require(hb == scale(lam * lam, h) and
                          xib == [scale(lam, x) for x in xi],
                          "exact_boundary_dilation", context)
            # xi has 2(n-1) real coordinates and Im(h) has weight two.
            jacobian_boundary = lam ** (2 * (n - 1)) * lam ** 2
            amplitude = lam ** n
            check.require(amplitude ** 2 == jacobian_boundary,
                          "exact_boundary_unitary_density", context)
            # In the Siegel INTERIOR, h has two real coordinates rather than
            # the single boundary coordinate Im(h). These are different
            # Hilbert measures and have different unitary half-density factors.
            jacobian_interior = lam ** (2 * (n - 1)) * lam ** 4
            amplitude_interior = lam ** (n + 1)
            check.require(amplitude_interior ** 2 == jacobian_interior,
                          "exact_siegel_interior_unitary_density", context)
            check.require(amplitude_interior != amplitude and
                          amplitude_interior / amplitude == lam,
                          "expected_naive_boundary_restriction_mismatch", context)

            cp = compact_rotation(n, r)
            check.require(determinant(cp) == ONE and
                          matmul(dagger(cp), cp) == identity(n + 1),
                          "exact_compact_positive_form", context)
            for z in zs:
                cz, dz, _ = fractional_action(cp, z)
                for w in zs:
                    cw, dw, _ = fractional_action(cp, w)
                    multiplier = power(mul(dz, conj(dw)), p)
                    check.require(mul(multiplier, kernel(cz, cw, True)) == kernel(z, w, True),
                                  "exact_compact_weighted_kernel", context)

        # Normalized ball Bergman monomials z0^m z1^ell. The transverse
        # monomial is fixed while the boost changes m by plus or minus one.
        for ell in range(5):
            def monomial_norm_squared(m):
                return Q(math.factorial(n) * math.factorial(m) * math.factorial(ell),
                         math.factorial(n + m + ell))

            for m in range(7):
                raising_squared = (m + ell + p) ** 2 * (
                    monomial_norm_squared(m + 1) / monomial_norm_squared(m))
                check.require(raising_squared == (m + 1) * (m + ell + p),
                              "exact_jacobi_raising_norm_ratio", f"n={n}, ell={ell}, m={m}")
                if m:
                    lowering_squared = m * m * (
                        monomial_norm_squared(m - 1) / monomial_norm_squared(m))
                    check.require(lowering_squared == m * (m + ell + p - 1),
                                  "exact_jacobi_lowering_norm_ratio", f"n={n}, ell={ell}, m={m}")


def floating_boost(t, z):
    c, s = math.cosh(t), math.sinh(t)
    d = c + s * z[0]
    return [(c * z[0] + s) / d, *[x / d for x in z[1:]]], d


def floating_kernel(z, w):
    return (1 - sum(a * b.conjugate() for a, b in zip(z, w))) ** (-(len(z) + 1))


def derivative_checks(check):
    results = []
    for n in (2, 3, 4):
        z = [complex(0.12 + 0.01 * j, -0.06 + 0.02 * j) for j in range(n)]
        w = [complex(-0.13 + 0.02 * j, 0.11 - 0.01 * j) for j in range(n)]
        p = n + 1
        base = 1 - sum(a * b.conjugate() for a, b in zip(z, w))
        # d/dt|0 [d_-t(z)^-p k_w(g_-t z)]
        expected = p * (z[0] - w[0].conjugate()) * base ** (-p - 1)

        def section_pullback(t):
            back, d = floating_boost(-t, z)
            return d ** (-p) * floating_kernel(back, w)

        errors = []
        for exponent in (7, 8, 9, 10, 11):
            step = 2.0 ** (-exponent)
            approximation = (section_pullback(step) - section_pullback(-step)) / (2 * step)
            error = abs(approximation - expected)
            scaled_error = error / step ** 2
            check.require(error <= 25 * step ** 2,
                          "numeric_generator_error_bound", f"n={n}, h={step}, error={error}")
            errors.append({"step": step, "absolute_error": error,
                           "error_over_step_squared": scaled_error})
        ratios = [errors[j]["absolute_error"] / errors[j + 1]["absolute_error"]
                  for j in range(len(errors) - 1)]
        for ratio in ratios:
            check.require(3.8 < ratio < 4.2, "numeric_second_order_convergence",
                          f"n={n}, error reduction={ratio}")
        results.append({"dimension": n,
                        "analytic_derivative": {"real": expected.real, "imag": expected.imag},
                        "central_difference_errors": errors, "error_reduction_ratios": ratios,
                        "absolute_error_bound": "25 h^2",
                        "required_error_reduction_interval": [3.8, 4.2]})
    return results


def simpson_even(function, cutoff, step):
    """Twice Simpson's rule on [0,cutoff]; caller supplies an even integrand."""
    intervals = round(cutoff / step)
    if intervals % 2 or not math.isclose(intervals * step, cutoff):
        raise ValueError("Simpson interval count must be even and match cutoff")
    values = [function(j * step) for j in range(intervals + 1)]
    weighted = [values[0], values[-1]]
    weighted.extend((4 if j % 2 else 2) * values[j] for j in range(1, intervals))
    return 2 * step * math.fsum(weighted) / 3


def spectral_checks(check):
    """Independent floating quadrature, not an interval or symbolic certificate."""
    def density(gamma):
        return (1 + gamma * gamma) / (4 * math.cosh(math.pi * gamma / 2))

    probes = [("normalization", lambda x: density(x), 1.0),
              ("second_moment", lambda x: x * x * density(x), 3.0),
              ("fourth_moment", lambda x: x ** 4 * density(x), 33.0)]
    for t in (0.3, 1.0, 2.0):
        probes.append((f"characteristic_t_{t}",
                       lambda x, t=t: math.cos(t * x) * density(x),
                       math.cosh(t) ** -3))
    results = []
    for name, integrand, expected in probes:
        coarse = simpson_even(integrand, 40.0, 0.02)
        refined = simpson_even(integrand, 48.0, 0.01)
        absolute_error = abs(refined - expected)
        mesh_cutoff_difference = abs(refined - coarse)
        check.require(absolute_error < 1e-10, "numeric_spectral_quadrature",
                      f"{name}, actual={refined}, expected={expected}")
        check.require(mesh_cutoff_difference < 1e-10, "numeric_spectral_refinement",
                      f"{name}, coarse/refined difference={mesh_cutoff_difference}")
        results.append({"name": name, "expected": expected,
                        "coarse": {"cutoff": 40.0, "step": 0.02, "value": coarse},
                        "refined": {"cutoff": 48.0, "step": 0.01, "value": refined},
                        "absolute_error": absolute_error,
                        "mesh_cutoff_difference": mesh_cutoff_difference})
    return {"scope": "Floating Simpson diagnostics, not a certified spectral theorem or trace formula.",
            "density": "(1+gamma^2)/(4*cosh(pi*gamma/2))",
            "vacuum_characteristic_function": "sech(t)^3",
            "absolute_tolerance": 1e-10, "probes": results}


def run():
    check = Checks()
    exact_checks(check)
    derivatives = derivative_checks(check)
    spectrum = spectral_checks(check)
    return {"status": "passed", "dimensions": [2, 3, 4],
            "scope": "Finite geometric-component diagnostics; not a full DRK or arithmetic proof.",
            "exact_arithmetic": "Gaussian rationals, Python fractions.Fraction",
            "counts": check.counts,
            "total_checks": sum(check.counts.values()),
            "finite_difference_diagnostics": derivatives,
            "spectral_quadrature_diagnostics": spectrum,
            "interpretation": [
                "Raw scalar ball-kernel coefficients change under nontrivial boosts.",
                "The prescribed geometric section multiplier restores the exact Gram pairing.",
                "The same component identities pass in dimensions 2, 3 and 4; no dimension selection is tested.",
                "A real boost preserves the indefinite carrier form, not the positive carrier form.",
                "The compact cos/i-sin continuation preserves the positive carrier form.",
                "Boundary coordinate dilation has Jacobian exp(2nt) and positive-pullback unitary amplitude exp(nt).",
                "Siegel interior Lebesgue dilation has Jacobian exp(2(n+1)t) and unitary amplitude exp((n+1)t).",
                "Naive restriction of the interior representation to the boundary does not intertwine these two amplitudes.",
                "The carried J-unitary frame regenerates its conjugated boost generator using the true inverse, not the dagger.",
                "The CH2 vacuum spectral density passes normalization, moment and Fourier-transform probes; this is not a full operator trace.",
            ]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="also save a machine-readable result")
    args = parser.parse_args()
    result = run()
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(result, indent=2) + "\n")
    numeric = sum(value for name, value in result["counts"].items() if name.startswith("numeric_"))
    print(f"PASS: {result['total_checks'] - numeric} exact rational checks and {numeric} numerical checks; CH^n, n=2,3,4.")
    print("Raw coefficients change; canonical weighted section Gram identities hold. No full DRK or RH claim.")
    for row in result["finite_difference_diagnostics"]:
        finest = row["central_difference_errors"][-1]
        print(f"  n={row['dimension']}: generator finite-difference error {finest['absolute_error']:.3e} at h={finest['step']:.3e}; second-order scaling passed.")
    spectral = result["spectral_quadrature_diagnostics"]["probes"]
    max_error = max(row["absolute_error"] for row in spectral)
    print(f"  CH2 vacuum density: {len(spectral)} quadrature probes passed; maximum absolute error {max_error:.3e}.")
    if args.json:
        print(f"Results: {args.json.resolve()}")


if __name__ == "__main__":
    main()
