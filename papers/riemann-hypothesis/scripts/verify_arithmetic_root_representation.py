"""Check the repaired representation on explicitly synthetic root multisets.

These are algebraic controls, not candidate arithmetic zeros or RH evidence.
The faithful Mellin packet is reused from the existing manuscript scripts.
"""

import numpy as np

from faithful_packet_cancellation import moment


def model(roots):
    roots = np.asarray(roots, dtype=complex)
    z = roots - 0.5
    used = set()
    partner = []
    for target in 1 - roots.conjugate():
        candidates = [j for j, root in enumerate(roots)
                      if j not in used and abs(root-target) < 1e-12]
        if not candidates:
            raise ValueError("Root multiplicities are not reciprocal")
        partner.append(candidates[0])
        used.add(candidates[0])
    J = np.eye(len(z))[partner]
    H = np.diag(-1j*z)
    v = moment(z, radius=1/32, factors=32)
    return roots, z, J, H, v


def check_close(name, actual, expected, tolerance=2e-11):
    error = np.linalg.norm(np.asarray(actual)-np.asarray(expected))
    scale = 1+np.linalg.norm(np.asarray(expected))
    assert error < tolerance*scale, (name, error, scale)


def run_case(name, roots, on_line):
    roots, z, J, H, v = model(roots)
    n = len(roots)
    eye = np.eye(n)
    check_close("J involution", J@J, eye)
    check_close("J Hermitian", J.conj().T, J)
    check_close("normal operator", H.conj().T@H, H@H.conj().T)
    check_close("J self-adjoint generator", H.conj().T@J, J@H)
    check_close("reciprocal packet transform", J@v, v.conjugate())
    s_star = 2.0
    log_derivative = np.sum(1/(s_star-roots))
    characteristic_errors = []
    for s in [0.23+0.17j, 0.9+1.7j, 2.2-0.8j]:
        L = (H+1j*(s-0.5)*eye)@np.linalg.inv(H+1j*(s_star-0.5)*eye)
        delta = L-eye
        det2 = np.linalg.det(L)*np.exp(-np.trace(delta))
        normalized = np.exp((s-s_star)*log_derivative)*det2
        exact = np.prod((s-roots)/(s_star-roots))
        check_close("normalized characteristic", normalized, exact)
        characteristic_errors.append(abs(normalized-exact))

    for rho in set(roots):
        diagonal = (rho-roots)/(s_star-roots)
        nullity = int(np.count_nonzero(abs(diagonal) < 1e-12))
        multiplicity = int(np.count_nonzero(abs(roots-rho) < 1e-12))
        assert nullity == multiplicity

    maximum_defect = 0.0
    for t in [-2.0, -0.4, 0.0, 0.6, 2.0]:
        D = np.diag(np.exp(z*t))
        check_close("reciprocal covariance", D.conj().T@J@D, J)
        check_close("group inverse", D@np.diag(np.exp(-z*t)), eye)
        covariance = np.vdot(v, J@D@v)
        exact_covariance = np.sum(v*v*np.exp(z*t))
        check_close("arithmetic signed covariance", covariance, exact_covariance)
        evolved = D@v
        defect = np.vdot(evolved, evolved).real-np.vdot(v, v).real
        formula = np.sum(abs(v)**2*(np.cosh(2*z.real*t)-1))
        lower = 2*t*t*np.sum(z.real**2*abs(v)**2)
        check_close("faithful norm defect", defect, formula)
        assert defect >= lower-1e-11
        maximum_defect = max(maximum_defect, defect)
        if on_line:
            check_close("positive covariance on line", D.conj().T@D, eye)
        elif t != 0:
            assert defect > 1e-5

        for value in z:
            W = np.diag([np.exp(value*t), np.exp(-value.conjugate()*t),
                         np.exp((value.conjugate()-value)*t)])
            null_metric = np.array([[0,1,0],[1,0,0],[0,0,1]])
            check_close("packet determinant one", np.linalg.det(W), 1)
            check_close("packet reciprocal metric", W.conj().T@null_metric@W, null_metric)
            excess = np.trace(W.conj().T@W).real-3
            check_close("packet positive trace defect", excess, 4*np.sinh(value.real*t)**2)

    # The generator's positive-metric residual is explicit even though its
    # reciprocal-metric residual is zero.
    check_close("positive generator residual", H.conj().T-H, 2j*np.diag(z.real))
    epsilon = 1e-4
    energy_plus = np.sum(abs(v)**2*(np.cosh(2*z.real*epsilon)-1))
    curvature = 2*energy_plus/epsilon**2
    check_close("defect curvature", curvature, 4*np.sum(z.real**2*abs(v)**2), 2e-7)
    print(f"{name}: {n} synthetic root occurrences, "
          f"max characteristic error={max(characteristic_errors):.3e}, "
          f"max norm defect={maximum_defect:.12g}")


def check_exact_nonpositive_kernel():
    # A finite reciprocal packet can have exact reproducing evaluation
    # while its Hermitian form is indefinite. This is not a DRK example.
    b, gamma = 0.1, 0.7
    def kernel(t, u):
        return 2*np.exp(1j*gamma*(u-t))*np.cosh(b*(u-t))
    nodes = [0.0, 1.2]
    G = np.array([[kernel(t, u) for u in nodes] for t in nodes])
    assert np.linalg.det(G).real < 0
    # Reproduction on the span of these two kernel sections is exact.
    coefficient = np.array([0.3+0.4j, -0.2+0.5j])
    values = G@coefficient
    query = 0.8
    row = np.array([kernel(query, t) for t in nodes])
    reproduced = row@np.linalg.solve(G, values)
    check_close("finite exact reproduction", reproduced, row@coefficient)
    print(f"Synthetic Hermitian-kernel control: det(Gram)={np.linalg.det(G).real:.12g}; "
          "evaluation reproduction exact, positivity fails.")


if __name__ == "__main__":
    run_case("Critical-line control", [0.5+1.3j, 0.5-1.3j,
             0.5+2.1j, 0.5-2.1j, 0.5+2.1j, 0.5-2.1j], True)
    run_case("Off-line reciprocal control", [0.6+1.3j, 0.4+1.3j,
             0.6-1.3j, 0.4-1.3j, 0.5+2.1j, 0.5-2.1j], False)
    check_exact_nonpositive_kernel()
    print("All algebraic checks passed. No arithmetic zero locations were used.")
