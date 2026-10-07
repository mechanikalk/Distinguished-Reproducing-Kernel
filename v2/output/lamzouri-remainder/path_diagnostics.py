"""Synthetic checks for zero-state-path.md; no arithmetic zero data or certificates.

Run with Python and NumPy. Writes path-results.json beside this file.
"""
import json
from pathlib import Path
import numpy as np

nodes, weights = np.polynomial.legendre.leggauss(180)

# Sharp first-order cutoff example: psi=sin(pi*y/L)*exp(i*gamma*y)
# on (0,L), extended by zero. It belongs to H^1(R); not an H^2 test.
cutoffs = []
for displacement in (0.0, 0.1, 0.25):
    for length in (5.0, 20.0, 100.0):
        y = (nodes + 1) * length / 2
        w = weights * length / 2
        packet = np.sin(np.pi * y / length)
        derivative = (np.pi / length) * np.cos(np.pi * y / length)
        norm_sq = float(w @ packet**2)
        residual_sq = float(w @ (derivative - displacement * packet)**2)
        observed = residual_sq / norm_sq
        exact = displacement**2 + (np.pi / length)**2
        assert abs(observed - exact) < 1e-12
        cutoffs.append({"displacement": displacement, "support_length": length,
                        "relative_residual_squared": observed,
                        "off_axis_floor_squared": displacement**2})

# A finite positive diagonal operator tests the domain/resolvent algebra and
# the approximation error estimate. These eigenvalues are synthetic.
eigenvalues = np.arange(1, 17, dtype=float)**2 + 1
base = -1.0
resolvent = 1 / (eigenvalues - base)
rank = 8
approx = resolvent.copy()
approx[rank:] = 0
tail = float(np.max(abs(resolvent - approx)))
rho = 0.6 + 1.3j
parameter = rho * (1 - rho)
a = parameter - base
u = np.zeros(16, dtype=complex)
u[0] = 1
v = resolvent * u
residual = (eigenvalues - parameter) * v
pencil_residual = u - a * resolvent * u
epsilon = float(np.linalg.norm(u - a * approx * u))
q = epsilon + abs(a) * tail
assert q < 1
assert np.linalg.norm(residual - pencil_residual) < 1e-13
relative = float(np.linalg.norm(residual) / np.linalg.norm(v))
upper = float(abs(a) * q / (1 - q))
assert abs(parameter.imag) <= relative + 1e-13
assert relative <= upper + 1e-13

# Uniform Fourier weight eta=1 on [-1/2,1/2]. All real labels are simple;
# there is one nonreal conjugate pair of multiplicity one.
t = nodes / 2
w = weights / 2
sqrt_w = np.sqrt(w)

def feature(z):
    return sqrt_w * np.exp(-2j * np.pi * t * z)

z = 0.25j
g = (feature(z) + feature(z.conjugate())) / 2
h = (feature(z) - feature(z.conjugate())) / (2j)
leakage = []
for real_labels in ([], [-0.75, 0.75], [-1.5, -0.75, 0.75, 1.5]):
    real_features = [feature(x) for x in real_labels]
    V = np.column_stack(real_features + [g])
    basis, _ = np.linalg.qr(V, mode="reduced")
    complement = h - basis @ (basis.conj().T @ h)
    ell = float(np.vdot(complement, complement).real)
    G = V.conj().T @ V
    b = V.conj().T @ h
    h_norm_sq = float(np.vdot(h, h).real)
    schur = float((h_norm_sq - np.vdot(b, np.linalg.solve(G, b))).real)
    F = np.column_stack(real_features + [g, h])
    signs = np.array([1.0] * len(real_labels) + [2.0, -2.0])
    full_gram = F.conj().T @ F
    column_norms = np.sqrt(np.diag(full_gram).real)
    normalized_gram = full_gram / np.outer(column_norms, column_norms)
    kappa = float(np.linalg.eigvalsh(normalized_gram)[0])
    energy = float(np.sum(signs[:, None] * signs[None, :] * abs(full_gram)**2))
    n = len(real_labels)
    mass = n + 2
    slack = energy - 2 * mass + n
    assert ell > 0
    assert abs(ell - schur) < 1e-10
    assert slack >= 4 * ell - 1e-11
    assert kappa > 0
    assert ell >= kappa * h_norm_sq - 1e-12
    assert h_norm_sq >= 4 * np.pi**2 * z.imag**2 / 12 - 1e-12
    leakage.append({"real_labels": real_labels, "pair_label": [z.real, z.imag],
                    "leakage": ell, "leakage_fraction": ell / h_norm_sq,
                    "counting_gain": 4 * ell, "full_counting_slack": slack,
                    "gram_condition_number": float(np.linalg.cond(G)),
                    "normalized_full_gram_min_eigenvalue": kappa,
                    "schur_identity_error": abs(ell - schur)})
assert all(leakage[i + 1]["leakage"] < leakage[i]["leakage"]
           for i in range(len(leakage) - 1))

result = {
    "status": "synthetic floating-point checks, not interval certificates or arithmetic estimates",
    "cutoff_floor": cutoffs,
    "finite_resolvent": {"parameter": [parameter.real, parameter.imag],
                         "operator_norm_tail": tail, "finite_pencil_residual": epsilon,
                         "combined_error_q": q, "relative_residual": relative,
                         "imaginary_parameter_lower_bound": abs(parameter.imag),
                         "derived_upper_bound": upper},
    "nonreal_pair_leakage": leakage,
}
Path(__file__).with_name("path-results.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
