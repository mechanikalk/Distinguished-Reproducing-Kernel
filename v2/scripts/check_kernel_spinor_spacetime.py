#!/usr/bin/env python3
"""Exact component audit of the proposed DRK kernel -> spinor -> spacetime route.

Run: python3 scripts/check_kernel_spinor_spacetime.py [--write]

Uses the same Gaussian-rational helpers as the existing carried-return tests.
No package installation, floating arithmetic, saved test results, or new DRK
axiom is used. Matrix checks are finite exact diagnostics, not Lean proofs.
General deductions and analytic/topological inputs are identified separately
in the JSON. This tests the implemented CH2/CP2 quarter-return construction;
it does not decide universal selection by the complete DRK datum.

The negative soldering result assumes a FIXED real-linear map intertwining
the tangent return and its Hermitian-bilinear action. A state-dependent map
is explicitly tested separately and is NOT excluded by that result.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
import json
from math import factorial
from pathlib import Path

from check_ball_family import ONE, ZERO, add, conj, determinant, mul, neg, scale
from check_carried_anchor_transport import (
    apply_matrix, inner, kernel, matrix_add, matrix_scale, pair_generator,
    scalar, second_tangent,
)
from check_carried_spinor_oscillator import (
    creator, diagonal, exterior_derivative, exterior_lift, matrix_power,
    symmetric_power, zeros,
)
from check_matrix_examples import dagger, identity, power


ROOT = Path(__file__).resolve().parents[1]
I = scalar(0, 1)


def transpose(a):
    return [list(row) for row in zip(*a)]


def mm(a, b):
    """Real/rational matrix multiplication, distinct from Gaussian helpers."""
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def ident(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def real_rank(matrix):
    a = [[F(x) for x in row] for row in matrix]
    row = 0
    for column in range(len(a[0])):
        pivot = next((i for i in range(row, len(a)) if a[i][column]), None)
        if pivot is None:
            continue
        a[row], a[pivot] = a[pivot], a[row]
        denominator = a[row][column]
        a[row] = [x / denominator for x in a[row]]
        for i in range(len(a)):
            if i != row:
                coefficient = a[i][column]
                a[i] = [x - coefficient * y for x, y in zip(a[i], a[row])]
        row += 1
        if row == len(a):
            break
    return row


def gmm(a, b):
    # Imported here so the rational and Gaussian products stay visibly distinct.
    from check_matrix_examples import matmul
    return matmul(a, b)


def real_vector(v):
    return [part for z in v for part in z]


def realification(a):
    n = len(a)
    result = [[F(0) for _ in range(2 * n)] for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            re, im = a[i][j]
            result[2*i][2*j], result[2*i][2*j+1] = re, -im
            result[2*i+1][2*j], result[2*i+1][2*j+1] = im, re
    return result


def hermitian(x):
    t, x1, x2, x3 = x
    return [[scalar(t+x3), scalar(x1, -x2)],
            [scalar(x1, x2), scalar(t-x3)]]


def hermitian_coordinates(a):
    assert a == dagger(a)
    return [(a[0][0][0] + a[1][1][0])/2, a[0][1][0],
            -a[0][1][1], (a[0][0][0] - a[1][1][0])/2]


def conjugate_by(a, x):
    return gmm(gmm(a, x), dagger(a))


def bilinear_representation(a):
    return transpose([hermitian_coordinates(conjugate_by(a, hermitian(x)))
                      for x in ident(4)])


def intertwiner_equations(source, target):
    """All coefficients of E source - target E for an unknown real 4x4 E."""
    equations = []
    for i in range(4):
        for j in range(4):
            row = []
            for p in range(4):
                for q in range(4):
                    row.append((source[q][j] if i == p else F(0))
                               - (target[i][p] if q == j else F(0)))
            equations.append(row)
    return equations


def frame(u, m):
    return [[u[i], m[i]] for i in range(2)]


def solder_matrix(w):
    """A constructed state-dependent local map, NOT inferred from scalar K.

    e_w(v) = w H(Re a, Im a, Re b, Im b) w*, (a,b)=w* v.
    It chooses Re(a) as time. Other choices are not ruled out by covariance.
    """
    columns = []
    for v in ([ONE, ZERO], [I, ZERO], [ZERO, ONE], [ZERO, I]):
        coefficients = apply_matrix(dagger(w), v)
        columns.append(hermitian_coordinates(
            conjugate_by(w, hermitian(real_vector(coefficients)))))
    return transpose(columns)


def flip_metric(g, n):
    """gamma=2(Gn)(Gn)^T/G(n,n)-G; no square roots required."""
    gn = [sum((g[i][j] * n[j] for j in range(len(n))), F(0))
          for i in range(len(n))]
    length2 = sum((x*y for x, y in zip(n, gn)), F(0))
    assert length2 > 0
    return [[2*gn[i]*gn[j]/length2-g[i][j] for j in range(len(n))]
            for i in range(len(n))]


def kernel_metric(epsilon, z):
    """G=Re(h^K), not the manuscript's rescaled 4/3 G convention.

    h_ij=3(delta_ij/B-eps*conj(z_i)*z_j/B^2). In realification
    convention v* M v the Hermitian matrix is h^T, hence outer z z*.
    """
    b = 1 + epsilon * inner(z, z)[0]
    assert b > 0
    m = [[add(scalar(F(3, 1)/b if i == j else 0),
              scale(-F(3*epsilon, 1)/(b*b), mul(z[i], conj(z[j]))))
          for j in range(2)] for i in range(2)]
    return realification(m)


def rational_det(a):
    value = determinant([[scalar(x) for x in row] for row in a])
    assert value[1] == 0
    return value[0]


class Audit:
    def __init__(self):
        self.counts = Counter()

    def check(self, condition, category):
        if not condition:
            raise AssertionError(category)
        self.counts[category] += 1


def run():
    a = Audit()
    eta = [[F(1 if i == 0 else -1) if i == j else F(0)
            for j in range(4)] for i in range(4)]
    # Complete finite kernel space, not a truncation of the noncompact RKHS.
    monomials = [(i, j) for i in range(4) for j in range(4-i)]
    points = [(F(i), F(j)) for i, j in monomials]
    gram = [[(1+x*u+y*v)**3 for u, v in points] for x, y in points]
    a.check(len(monomials) == real_rank(gram) == 10, "compact_kernel_rank")
    for z in points:
        for w in points:
            expansion = sum(F(factorial(3), factorial(i)*factorial(j)*factorial(3-i-j))
                            * (z[0]*w[0])**i * (z[1]*w[1])**j
                            for i, j in monomials)
            a.check(expansion == (1+z[0]*w[0]+z[1]*w[1])**3,
                    "complete_cubic_expansion")

    p0 = diagonal([ONE, ZERO, ZERO, ZERO])
    podd = diagonal([ZERO, ONE, ONE, ZERO])
    gammas = []
    for mode in range(2):
        c = creator(mode)
        gammas.extend([matrix_add(c, dagger(c)),
                       matrix_scale(I, matrix_add(c, matrix_scale(neg(ONE), dagger(c))))])
    for g in gammas:
        a.check(gmm(p0, gmm(g, p0)) == zeros(4), "zero_mode_vector_bilinear_vanishes")
    a.check(gmm(podd, p0) == zeros(4), "zero_mode_has_no_odd_doublet")

    frames = [([ONE, ZERO], ONE),
              ([scalar(F(3,5)), scalar(0,F(4,5))], scalar(F(3,5),F(4,5))),
              ([scalar(0,F(5,13)), scalar(F(12,13))], scalar(0,-1))]
    fixed_map_ranks = []
    for u, delta in frames:
        m = second_tangent(u, delta)
        q = pair_generator(u, m)
        w = frame(u, m)
        a.check(gmm(dagger(w), w) == identity(2), "carried_frame_unitary")
        a.check(gmm(q, q) == matrix_scale(neg(ONE), identity(2)), "actual_quarter_square")
        u_next = apply_matrix(q, u)
        m_next = second_tangent(u_next, delta)
        a.check(pair_generator(u_next, m_next) == q, "actual_generator_regeneration")
        a.check(frame(u_next, m_next) == gmm(q, w), "actual_frame_transport")
        spin = exterior_lift(q)
        spin_generator = exterior_derivative(q)
        a.check(matrix_power(spin, 4) == identity(4), "canonical_spin_return")
        a.check(gmm(spin_generator, spin_generator) == matrix_scale(neg(ONE), podd),
                "canonical_spin_generator_square")
        a.check(gmm(spin, p0) == p0, "scalar_spinor_component_fixed")
        # Inverse pullback on scalar polynomials uses (q*)^T on their coefficient tensors.
        for degree in range(4):
            rep = symmetric_power(transpose(dagger(q)), degree)
            a.check(matrix_power(rep, 4) == identity(degree+1), "all_compact_section_degrees")
        real_q, adj_q = realification(q), bilinear_representation(q)
        a.check(mm(adj_q, adj_q) == ident(4), "bilinear_return_square")
        a.check(mm(transpose(adj_q), mm(eta, adj_q)) == eta, "bilinear_minkowski_invariance")
        a.check([row[0] for row in adj_q] == [F(1), F(0), F(0), F(0)],
                "actual_return_fixes_timelike_identity")
        rank = real_rank(intertwiner_equations(real_q, adj_q))
        fixed_map_ranks.append(rank)
        a.check(rank == 16, "fixed_linear_soldering_nullity_zero")

        # Crucial scope check: the moving state frame evades the fixed-map obstruction.
        e = solder_matrix(w)
        e_next = solder_matrix(frame(u_next, m_next))
        a.check(real_rank(e) == 4, "moving_soldering_nondegenerate")
        a.check(mm(e_next, real_q) == mm(adj_q, e), "moving_soldering_covariance")
        gamma = mm(transpose(e), mm(eta, e))
        a.check(gamma == flip_metric(ident(4), real_vector(u)), "moving_soldering_metric")
        a.check(gamma != flip_metric(ident(4), real_vector(m)), "distinct_covariant_time_choices")
        for epsilon in (-1, 1):
            for z in ([ZERO, ZERO], [scalar(F(1,4),F(1,5)), scalar(F(1,6),-F(1,7))]):
                qz = apply_matrix(q, z)
                g, g_next = kernel_metric(epsilon, z), kernel_metric(epsilon, qz)
                a.check(mm(transpose(real_q), mm(g_next, real_q)) == g,
                        "kernel_metric_covariance")
                a.check(kernel(epsilon, qz, qz) == kernel(epsilon, z, z), "exact_kernel_return")
                for n in (u, m):
                    rn, rn_next = real_vector(n), real_vector(apply_matrix(q, n))
                    lorentz, lorentz_next = flip_metric(g, rn), flip_metric(g_next, rn_next)
                    a.check(mm(transpose(real_q), mm(lorentz_next, real_q)) == lorentz,
                            "state_lorentz_metric_covariance")
                    a.check(rational_det(lorentz) == -rational_det(g),
                            "state_lorentz_metric_volume")

    # The 10 zero modes are scalar spinors but have NONTRIVIAL orbital transport.
    quarter = [[ZERO, ONE], [neg(ONE), ZERO]]
    linear_pullback = symmetric_power(transpose(dagger(quarter)), 1)
    a.check(linear_pullback != identity(2), "actual_update_not_zero_mode_heat")
    # Abstract Lorentz boosts on Herm(2) do exist, but this A is not a tangent
    # kernel symmetry. This does not rule out the separately weighted CH2 boost.
    lorentz_spin = [[scalar(2), ZERO], [ZERO, scalar(F(1,2))]]
    lorentz_rep = bilinear_representation(lorentz_spin)
    a.check(mm(transpose(lorentz_rep), mm(eta, lorentz_rep)) == eta, "abstract_lorentz_boost")
    a.check(lorentz_rep[0][0] == F(17,8), "abstract_boost_moves_time")
    z = [scalar(F(1,4)), ZERO]
    az = apply_matrix(lorentz_spin, z)
    for epsilon in (-1, 1):
        a.check(kernel(epsilon, az, az) != kernel(epsilon, z, z),
                "linear_lorentz_boost_changes_scalar_kernel")
    # Existing CH2 projective boost: cosh(t)=5/4, sinh(t)=3/4. Its orthonormal
    # tangent transport at the origin is identity, despite its affine dilation.
    c = F(5,4)
    endpoint = [scalar(F(3,5)), ZERO]
    jac = [[scalar(1/(c*c)), ZERO], [ZERO, scalar(1/c)]]
    g_end = kernel_metric(-1, endpoint)
    rjac = realification(jac)
    a.check(mm(transpose(rjac), mm(g_end, rjac)) == kernel_metric(-1, [ZERO,ZERO]),
            "ch2_boost_riemannian_tangent_transport")
    orthonormalizer = [[scalar(c*c), ZERO], [ZERO, scalar(c)]]
    a.check(gmm(orthonormalizer, jac) == identity(2), "ch2_boost_not_fiber_lorentz_boost")
    a.check(kernel(-1, endpoint, endpoint) == scalar(c**6), "ch2_boost_chart_factor_retained")

    # User's Wick-like proposal: complexify the REAL four-dimensional tangent
    # and rotate just one real axis. This is not z -> i z in the original C2.
    wick = diagonal([I, ONE, ONE, ONE])
    wick_inverse = diagonal([neg(I), ONE, ONE, ONE])
    wick_metric = diagonal([neg(ONE), ONE, ONE, ONE])
    a.check(gmm(transpose(wick), wick) == wick_metric, "wick_one_axis_lorentz_form")
    a.check(gmm(dagger(wick), wick) == identity(4), "wick_uses_bilinear_not_hermitian_form")
    rq = [[scalar(x) for x in row] for row in realification(quarter)]
    wick_q = gmm(gmm(wick_inverse, rq), wick)
    a.check(gmm(transpose(wick_q), gmm(wick_metric, wick_q)) == wick_metric,
            "wick_actual_return_complex_orthogonal")
    a.check(any(x[1] for row in wick_q for x in row), "wick_actual_return_not_real_lorentz")
    a.check(any(x[0] for row in wick_q for x in row), "wick_actual_return_mixed_real_imaginary")
    # Q rotates (Re z1, Re z2) and (Im z1, Im z2) with one common angle.
    # Continuing only the first plane yields a boost+rotation, but changes Q.
    j02, j13 = zeros(4), zeros(4)
    j02[0][2], j02[2][0] = ONE, neg(ONE)
    j13[1][3], j13[3][1] = ONE, neg(ONE)
    a.check(matrix_add(j02, j13) == rq, "actual_return_two_real_planes")
    continued_boost = matrix_scale(I, gmm(gmm(wick_inverse, j02), wick))
    continued_generator = matrix_add(continued_boost, j13)
    a.check(all(x[1] == 0 for row in continued_generator for x in row),
            "separate_plane_continuation_real")
    a.check(matrix_add(gmm(transpose(continued_generator), wick_metric),
                       gmm(wick_metric, continued_generator)) == zeros(4),
            "separate_plane_continuation_lorentz_algebra")
    a.check(gmm(continued_generator, continued_generator)
            != matrix_scale(neg(ONE), identity(4)),
            "separate_plane_continuation_changes_actual_quadratic")
    complex_structure = realification(matrix_scale(I, identity(2)))
    a.check(mm(transpose(complex_structure), complex_structure) == ident(4),
            "original_complex_rotation_preserves_positive_metric")
    a.check(mm(transpose(complex_structure), mm(eta, complex_structure)) != eta,
            "lorentz_flip_breaks_original_hermitian_compatibility")
    split = [[F(-1 if i < 2 else 1) if i == j else F(0)
              for j in range(4)] for i in range(4)]
    a.check(mm(transpose(complex_structure), mm(split, complex_structure)) == split,
            "whole_complex_line_flip_has_split_signature")

    return {
        "status": "all exact component checks passed; fixed-kernel soldering obstructed, moving-frame Wick route locally compatible",
        "evidence_category": "Exact finite rational diagnostics plus separately stated mathematical deductions; no new Lean proof",
        "checks": dict(sorted(a.counts.items())),
        "total_checks": sum(a.counts.values()),
        "computed_results": {
            "compact_kernel_rank": 10,
            "compact_su2_degrees": [0,1,2,3],
            "compact_su2_dimensions": [1,2,3,4],
            "canonical_spinor_fiber_dimensions": [1,2,1],
            "fixed_soldering_linear_system_ranks": fixed_map_ranks,
            "fixed_soldering_unknown_count": 16,
            "moving_soldering_rank": 4,
        },
        "general_deductions": [
            {
                "claim": "No fixed real-linear soldering intertwines this tangent quarter and its Hermitian bilinear action",
                "proof": "Q^2=-I, whereas Ad_Q^2=Ad_{-I}=I. If E Q=Ad_Q E, then -E=E, hence E=0 over R.",
                "scope": "Fixed map at the same fiber, including a kernel-only natural soldering at the fixed origin. Does NOT exclude e_{Sigma'} Q=Ad_Q e_Sigma for moving states.",
            },
            {
                "claim": "No fixed Lorentzian form on the tangent carrier is invariant under Q",
                "proof": "Q-invariance and Q^2=-I give g(v,Qv)=0 and g(Qv,Qv)=g(v,v). A timelike v would give two orthogonal timelike directions. Thus the positive and negative indices are even.",
            },
            {
                "claim": "Dirac zero modes do not supply the odd spinor doublet",
                "analytic_input": "For the canonical Spin-c operator twisted by O(3), H^(0,q)(CP2,O(3))=0 for q>0, so every zero mode is locally (f,0,0,0).",
                "deduction": "P_odd psi=0 and psi* gamma_a psi=0 for the Euclidean Clifford vector current. This is not a statement about a separately postulated Lorentz Dirac current or derivative bilinears.",
            },
            {
                "claim": "A carried nonzero direction gives a local Lorentzian candidate with the same absolute metric volume",
                "formula": "gamma_N=2 G(N,.) tensor G(N,.)/G(N,N)-G",
                "proof": "In a G-orthonormal frame beginning with N/||N||, gamma=diag(1,-1,-1,-1). Under simultaneous transport of G and N it is covariant. det(gamma)=-det(G).",
                "scope": "An interpretation of carried state content. Selection of the timelike direction and a spacetime field is unproved. The choices N=nu and N=mu both pass covariance but disagree; this is not a counterexample to full DRK uniqueness.",
            },
            {
                "claim": "The maintained Riemannian connection is not the new Lorentzian metric connection",
                "proof": "Writing n=N/||N|| and alpha=G(n,.), nabla^G gamma=2[(nabla alpha) tensor alpha+alpha tensor (nabla alpha)]. Contracting with n shows vanishing iff nabla^G n=0. A parallel nonzero n implies Ric_G(n,n)=0, contradicting Ric_G=lambda G with lambda nonzero on CH2/CP2.",
                "scope": "For a smooth unit direction on an open set with the standard nonzero-curvature metric. A new Levi-Civita/spin connection must be constructed from the Lorentzian candidate; it is not D3's existing connection.",
            },
            {
                "claim": "CP2 cannot itself be a smooth globally Lorentzian spacetime",
                "proof": "Its cells have dimensions 0,2,4, so chi(CP2)=3. A closed manifold carrying a Lorentzian metric has chi=0 (use its time-orientation double cover and Poincare-Hopf).",
                "scope": "Does not exclude an open patch, a different emergent base, or a Lorentzian metric on the pullback tangent bundle over a space of carried frames. That pullback is not the tangent bundle of the higher-dimensional frame space.",
            },
        ],
        "operator_bridge": {
            "status": "analytic compatibility, not generator equality",
            "argument": "The quarter action is a holomorphic isometry with its induced unitary O(3) lift. Naturality of dbar and unitarity give U D3 = D3 U and preservation of ker(D3). On that kernel exp(-t D3^2)=I, whereas the actual orbital quarter acts nontrivially on degree-one monomials. Thus D3 and its heat flow do not generate the actual successor.",
        },
        "wick_rotation_test": {
            "local_result": "In a real G-orthonormal tangent frame, W=diag(i,1,1,1) gives W^T W=diag(-1,1,1,1). Its real orthogonal frame group is O(1,3), with oriented subgroup SO(1,3). This is the negative of the earlier gamma_N convention and has the same Lorentz group.",
            "complex_structure_distinction": "Multiplication by the original complex structure J preserves the positive metric. Changing the sign of one entire complex line gives signature (2,2). A one-real-axis Lorentz flip is not compatible with the original Kahler Hermitian structure.",
            "same_action_test": "For the actual real quarter Q, W^-1 Q W preserves the complexified Lorentz form but has both real and imaginary entries. No nonzero common scalar makes it real. Continuing the angle in just one of Q's two real rotation planes yields a real Lorentz generator but changes its Q^2=-I identity.",
            "moving_state_escape": "The state-dependent flip gamma_N is covariant when N moves with Q. The transformation relates different metrics gamma_Sigma and gamma_Sigma', rather than preserving a single fixed gamma. This passes the existing local return-covariance test without identifying the original quarter with a Lorentz boost.",
            "global_scope": "A choice of a smooth time line on all of CP2 is obstructed by chi=3. A changing real slice, an open region, or a different emergent base must be distinguished from globally changing signature on the same compact manifold.",
        },
        "open_obligations": [
            "Select a physical time direction, or another causal structure, from the same full DRK event; covariance alone does not select it.",
            "Construct a four-dimensional event manifold and a smooth carried-state field, with a globally nondegenerate soldering on that manifold.",
            "Relate the Lorentzian Levi-Civita/spin connection to the actual recursive dynamics; the canonical compact Dirac connection is different.",
            "Derive dynamics for that metric and any Einstein-like field equation from the actual update or an independently justified action.",
        ],
        "local_sources": [
            "Drk/Papers/NoFreeParameters/CarriedAnchorFrame.lean",
            "Drk/Papers/NoFreeParameters/GlobalReturnSuccessor.lean",
            "Drk/Papers/NoFreeParameters/IntrinsicPhaseSuccessor.lean",
            "Drk/Papers/NoFreeParameters/HyperbolicBoost.lean",
            "../papers/ch2-cp2-common-origin/tex/quantum-kernel.tex",
            "../papers/ch2-cp2-common-origin/tex/dirac-and-paths.tex",
            "papers/no-free-parameters/revisions/boost-exploration-v1.tex",
        ],
        "external_sources": [
            "https://web.math.ucsb.edu/~dai/book.pdf",
            "https://gigda.ugr.es/sanchezm/pdf/B_Libro%20Apuntes%20Lorentz.pdf",
            "https://arxiv.org/abs/1510.07365",
            "https://arxiv.org/abs/1702.05572",
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Write a diagnostic JSON report")
    args = parser.parse_args()
    result = run()
    if args.write:
        target = ROOT / "checks/kernel-spinor-spacetime-diagnostics.json"
        target.write_text(json.dumps(result, indent=2) + "\n")
    print(result["status"])
    print(f"{result['total_checks']} exact checks in {len(result['checks'])} categories")
