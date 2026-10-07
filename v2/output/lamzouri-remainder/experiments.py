"""Deterministic synthetic diagnostics. No sampled zeta zeros or certified numerics.

Run with: python3 output/lamzouri-remainder/experiments.py
Requires numpy. Writes results.json beside this script.
"""
import json
from pathlib import Path
import numpy as np

rng = np.random.default_rng(260902882)


def energy(a):
    return float(np.sum(np.abs(a) ** 2))


def psi(t):
    return np.where(t <= 2, (t - 1) ** 2, 2 * t - 3)


def adapted_basis(columns):
    basis = []
    for column in columns:
        v = column.copy()
        for _ in range(2):
            for e in basis:
                v -= e.dot(v) * e
        if np.linalg.norm(v) > 1e-10:
            basis.append(v / np.linalg.norm(v))
    return np.column_stack(basis)


two_vectors = []
for c in (0.0, 0.25, 0.5, 0.9, 0.999):
    v = np.array([[1.0, c], [0.0, np.sqrt(1 - c * c)]])
    a = v @ v.T
    evals = np.linalg.eigvalsh(a)
    two_vectors.append({
        "overlap": c,
        "full_slack": energy(a) - 2,
        "bessel_gap_gram_schmidt": energy(a) - energy(np.diag(a)),
        "bessel_gap_eigenbasis": energy(a) - energy(evals),
        "spectral_penalty": float(np.sum(psi(evals))),
    })

flag_identity_errors = []
transport_errors = []
spectral_margins = []
minimum_flag_corrections = []
for _ in range(50):
    n, r, k, d = 3, 2, 2, 9
    simple = rng.normal(size=(d, n))
    simple /= np.linalg.norm(simple, axis=0)
    multiple = rng.normal(size=(d, r))
    multiple /= np.linalg.norm(multiple, axis=0)
    multiplicities = rng.integers(2, 5, size=r)
    pair_multiplicities = rng.integers(1, 4, size=k)
    gs, hs = [], []
    a = simple @ simple.T + (multiple * multiplicities) @ multiple.T
    for m in pair_multiplicities:
        frame, _ = np.linalg.qr(rng.normal(size=(d, 2)))
        t = rng.uniform(0.1, 1.0)
        g, h = np.sqrt(1 + t * t) * frame[:, 0], t * frame[:, 1]
        gs.append(g)
        hs.append(h)
        a += 2 * m * (np.outer(g, g) - np.outer(h, h))
    mass = n + int(np.sum(multiplicities)) + 2 * int(np.sum(pair_multiplicities))
    basis = adapted_basis(list(multiple.T) + gs + list(simple.T) + hs)
    coordinates = basis.T @ a @ basis
    u, middle = r + k, n
    diagonal = np.diag(coordinates)
    target = np.diag([2.0] * u + [1.0] * middle + [0.0] * k)
    residual = energy(coordinates - target)
    corrections = [2 * (sum(diagonal[:u]) - 2 * u),
                   -2 * sum(diagonal[u + middle:]), float(n - middle)]
    slack = energy(a) - 2 * mass + n
    flag_identity_errors.append(abs(slack - residual - sum(corrections)))
    minimum_flag_corrections.append(min(corrections))
    ortho, _ = np.linalg.qr(rng.normal(size=(d, d)))
    transport_errors.append(abs(energy(ortho @ (coordinates - target) @ ortho.T) - residual))
    spectral = float(np.sum(psi(np.linalg.eigvalsh(simple.T @ simple))))
    spectral_margins.append(slack - spectral)

# Finite-dimensional quadrature model of the same Fourier features.
nodes, weights = np.polynomial.legendre.leggauss(160)
nodes, weights = nodes / 2, weights / 2
a0 = 1 / np.sqrt(2)
eta2 = np.cos(np.sqrt(2) * nodes) / (np.sqrt(2) * np.sin(a0))
labels = np.array([0.0, 0.6, 1.4 + 0.2j, 1.4 - 0.2j])
phi = np.sqrt(weights * eta2)[:, None] * np.exp(-2j * np.pi * nodes[:, None] * labels.conj())
gram = phi.conj().T @ phi
kernel = np.array([[np.sum(weights * eta2 * np.exp(-2j * np.pi * nodes * (z - w.conjugate())))
                    for w in labels] for z in labels])
state = rng.normal(size=len(nodes)) + 1j * rng.normal(size=len(nodes))
fvalues = phi.conj().T @ state
reproduction_error = max(abs(np.vdot(phi[:, j], state) - fvalues[j]) for j in range(len(labels)))

# Unit features at distinct integer labels for a uniform Fourier weight.
integers = np.arange(8)
integer_gram = np.sinc(integers[:, None] - integers[None, :])
integer_slack = energy(integer_gram) - len(integers)
best_quadratic_jet_residual = 4 * np.pi ** 4 / 45

result = {
    "status": "floating-point diagnostics on synthetic configurations; not a proof or zero-density estimate",
    "seed": 260902882,
    "two_unit_features": two_vectors,
    "random_conjugation_compatible_configurations": {
        "samples": 50,
        "max_flag_identity_error": max(flag_identity_errors),
        "max_orthogonal_transport_error": max(transport_errors),
        "min_nonnegative_correction": min(minimum_flag_corrections),
        "min_slack_minus_spectral_penalty": min(spectral_margins),
    },
    "fourier_feature_rkhs": {
        "quadrature_nodes": len(nodes),
        "max_gram_kernel_error": float(np.max(np.abs(gram - kernel))),
        "max_reproduction_error": float(reproduction_error),
        "min_gram_eigenvalue": float(np.min(np.linalg.eigvalsh(gram))),
    },
    "saturation_and_jet_obstruction": {
        "uniform_weight_integer_feature_slack": integer_slack,
        "best_scalar_quadratic_jet_residual_squared": best_quadratic_jet_residual,
        "orthogonal_multiplicity_1_or_2_slack": float(np.sum(np.array([1, 2, 1, 2]) ** 2) - 2 * 6 + 2),
    },
}
assert max(flag_identity_errors) < 1e-9
assert max(transport_errors) < 1e-9
assert min(minimum_flag_corrections) > -1e-9
assert min(spectral_margins) > -1e-9
assert np.max(np.abs(gram - kernel)) < 1e-12
assert abs(integer_slack) < 1e-12
destination = Path(__file__).with_name("results.json")
destination.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
