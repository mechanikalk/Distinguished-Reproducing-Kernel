"""Independent deterministic Fourier diagnostics for the combined defect bound.

Run: python3 output/lamzouri-remainder/combined_defect_diagnostics.py
Requires NumPy; writes combined-defect-diagnostics.json beside this script.

These are floating-point synthetic diagnostics, not interval certificates,
arithmetic zero data, an asymptotic density estimate, or a proof of RH.
The inequalities tested are from gram-window-progress.md sections 1 and 2.
No result from the earlier experiments.py script is imported.
"""

import hashlib
import json
import platform
from pathlib import Path

import numpy as np


SEED = 2609028821005
COARSE_NODES = 192
FINE_NODES = 384
RELATIVE_TOLERANCE = 3e-10


def configuration(name, simple=(), multiple=(), pairs=()):
    """Pairs are (real center, positive imaginary part, multiplicity)."""
    return {
        "name": name,
        "simple_real_labels": list(map(float, simple)),
        "multiple_real_labels": [[float(x), int(m)] for x, m in multiple],
        "conjugate_pairs": [[float(x), float(y), int(m)] for x, y, m in pairs],
    }


def configurations():
    # All edge cases occur for both weights. Distinct real labels are retained.
    cases = [
        configuration("empty"),
        configuration("one_simple", simple=[0.3]),
        configuration("one_double_real", multiple=[(0.2, 2)]),
        configuration("higher_multiple_reals", multiple=[(-1.1, 3), (1.2, 5)]),
        configuration("orthogonal_integer_simples", simple=range(-3, 4)),
        configuration("clustered_simples", simple=[-0.45, -0.15, 0.15, 0.45]),
        configuration("isolated_small_pair", pairs=[(0.0, 0.01, 1)]),
        configuration("isolated_pair_with_excess", pairs=[(0.2, 0.3, 3)]),
        configuration("pairs_only", pairs=[(-1.8, 0.14, 1), (1.5, 0.35, 2)]),
        configuration("no_simple_mixed", multiple=[(-2.1, 4), (1.1, 2)],
                      pairs=[(-0.3, 0.21, 2)]),
        configuration("no_pair_mixed", simple=[-2.8, 0.4, 2.7],
                      multiple=[(-1.2, 2), (1.6, 4)]),
        configuration("all_types", simple=[-3.9, -0.7, 2.3],
                      multiple=[(-2.5, 2), (3.8, 3)],
                      pairs=[(0.6, 0.18, 1), (5.1, 0.32, 2)]),
    ]
    rng = np.random.default_rng(SEED)
    for index in range(18):
        n = index % 6
        r = (index // 2) % 4
        k = (index // 3) % 4
        if n + r + k == 0:
            k = 1
        centers = np.cumsum(rng.uniform(0.75, 1.45, n + r + k))
        centers -= np.mean(centers)
        centers += rng.uniform(-0.4, 0.4)
        rng.shuffle(centers)
        simple = centers[:n]
        multiple = [(x, rng.integers(2, 6)) for x in centers[n:n + r]]
        pairs = [(x, rng.uniform(0.08, 0.48), rng.integers(1, 4))
                 for x in centers[n + r:]]
        cases.append(configuration(f"generated_{index:02d}", simple, multiple, pairs))
    assert len(cases) == 30
    return cases


def frobenius_squared(matrix):
    return float(np.sum(np.abs(matrix) ** 2))


def psi(eigenvalues):
    return np.where(eigenvalues <= 2.0, (eigenvalues - 1.0) ** 2,
                    2.0 * eigenvalues - 3.0)


def evaluate(case, weight_name, quadrature_nodes):
    nodes, quadrature_weights = np.polynomial.legendre.leggauss(quadrature_nodes)
    nodes, quadrature_weights = nodes / 2, quadrature_weights / 2
    if weight_name == "uniform":
        density = np.ones_like(nodes)
    elif weight_name == "limiting_cosine":
        density = np.cos(np.sqrt(2) * nodes) / (np.sqrt(2) * np.sin(1 / np.sqrt(2)))
    else:
        raise ValueError(weight_name)
    amplitudes = np.sqrt(quadrature_weights * density)

    def feature(z):
        return amplitudes * np.exp(-2j * np.pi * nodes * z)

    def realify(vector):
        # On the C-real subspace this real inner product is the Hilbert product.
        return np.concatenate((vector.real, vector.imag))

    simples = [feature(x) for x in case["simple_real_labels"]]
    multiples = [feature(x) for x, _ in case["multiple_real_labels"]]
    gs, hs = [], []
    for x, y, _ in case["conjugate_pairs"]:
        f, fbar = feature(x + 1j * y), feature(x - 1j * y)
        gs.append((f + fbar) / 2)
        hs.append((f - fbar) / (2j))
    n, r, k = len(simples), len(multiples), len(gs)
    u, v, dimension = r + k, r + k + n, r + 2 * k + n
    multiple_masses = np.array([m for _, m in case["multiple_real_labels"]], dtype=float)
    pair_masses = np.array([m for _, _, m in case["conjugate_pairs"]], dtype=float)
    mass = float(n + np.sum(multiple_masses) + 2 * np.sum(pair_masses))
    excess = mass - n - 2 * u
    complex_columns = multiples + gs + simples + hs
    ambient_features = np.column_stack([realify(f) for f in complex_columns]) \
        if dimension else np.zeros((2 * quadrature_nodes, 0))
    basis, coordinates = np.linalg.qr(ambient_features, mode="reduced")
    singular_values = np.linalg.svd(ambient_features, compute_uv=False)
    smallest_singular = float(singular_values[-1]) if dimension else None
    condition = float(singular_values[0] / singular_values[-1]) if dimension else None
    feature_reconstruction = float(np.linalg.norm(ambient_features - basis @ coordinates))
    orthogonality_error = float(np.linalg.norm(basis.T @ basis - np.eye(dimension)))
    complex_gram = np.array([[np.vdot(f, g) for g in complex_columns]
                            for f in complex_columns], dtype=complex).reshape(dimension, dimension)
    reality_error = float(np.max(np.abs(complex_gram.imag))) if dimension else 0.0

    # The ordered QR basis is adapted to U, V, W. No eigenvalue truncation occurs.
    signs = np.concatenate((multiple_masses, 2 * pair_masses,
                            np.ones(n), -2 * pair_masses))
    operator = (coordinates * signs) @ coordinates.T
    simple_coordinates = coordinates[:, u:v]
    h_coordinates = coordinates[:, v:]
    simple_gram = simple_coordinates.T @ simple_coordinates
    raw_simple_eigenvalues = np.linalg.eigvalsh(simple_gram)
    gram_minimum = float(raw_simple_eigenvalues[0]) if n else None
    assert gram_minimum is None or gram_minimum > 0
    spectral_defect = float(np.sum(psi(raw_simple_eigenvalues)))
    leakage_u = float(np.sum(pair_masses * np.sum(h_coordinates[u:, :] ** 2, axis=0)))
    leakage_v = float(np.sum(pair_masses * np.sum(h_coordinates[v:, :] ** 2, axis=0)))
    simple_projection_u = float(np.sum(simple_coordinates[:u, :] ** 2))
    energy = frobenius_squared(operator)
    delta = energy - 2 * mass + n
    target = np.diag(np.concatenate((2 * np.ones(u), np.ones(n), np.zeros(k))))
    residual = frobenius_squared(operator - target)
    residual_identity_rhs = (residual + 2 * excess + 2 * simple_projection_u
                             + 4 * leakage_u + 4 * leakage_v)
    first_trace = float(np.trace(operator[:u, :u]))
    last_trace = float(np.trace(operator[v:, v:]))

    # Independently check the intermediate negative-part mechanism of section 2.
    positive_simple = simple_coordinates @ simple_coordinates.T
    auxiliary_q = operator - positive_simple
    q_eigenvalues, q_eigenvectors = np.linalg.eigh(auxiliary_q)
    q_minus = (q_eigenvectors * np.maximum(-q_eigenvalues, 0.0)) @ q_eigenvectors.T
    simple_basis, _ = np.linalg.qr(simple_coordinates, mode="reduced")
    kernel_projection = np.eye(dimension) - simple_basis @ simple_basis.T
    kernel_negative_trace = float(np.trace(kernel_projection @ q_minus))
    v_complement_negative_trace = float(np.trace(q_minus[v:, v:]))
    scalar_refinement_margin = (
        frobenius_squared(positive_simple - q_minus) + 4 * np.trace(q_minus)
        - 2 * np.trace(positive_simple) + n - spectral_defect
        - 4 * kernel_negative_trace)
    result = {
        "quadrature_nodes": quadrature_nodes,
        "n_simple": n, "r_multiple": r, "k_pairs": k,
        "u_dimension": u, "v_dimension": v, "w_dimension": dimension,
        "M_total_multiplicity": mass, "E_multiplicity_excess": excess,
        "S_operator_energy": energy, "Delta": delta,
        "D_simple_gram_spectral_defect": spectral_defect,
        "L_U": leakage_u, "L_V": leakage_v,
        "operator_target_residual_squared": residual,
        "simple_projection_U_energy": simple_projection_u,
        "combined_lower_bound": spectral_defect + 8 * leakage_v + 2 * excess,
        "combined_margin": delta - spectral_defect - 8 * leakage_v - 2 * excess,
        "full_residual_identity_rhs": residual_identity_rhs,
        "full_residual_identity_error": abs(delta - residual_identity_rhs),
        "full_residual_bound_margin": delta - residual - 8 * leakage_v - 2 * excess,
        "first_block_identity_error": abs(first_trace - 2 * u - excess
                                          - simple_projection_u - 2 * leakage_u),
        "last_block_identity_error": abs(last_trace + 2 * leakage_v),
        "trace_mass_error": abs(float(np.trace(operator)) - mass),
        "negative_part_scalar_refinement_margin": float(scalar_refinement_margin),
        "kernel_to_V_complement_trace_margin": kernel_negative_trace - v_complement_negative_trace,
        "V_complement_to_leakage_trace_margin": v_complement_negative_trace - 2 * leakage_v,
        "feature_span_smallest_singular_value": smallest_singular,
        "feature_span_condition_number": condition,
        "simple_gram_smallest_eigenvalue_raw": gram_minimum,
        "feature_reconstruction_error": feature_reconstruction,
        "orthonormal_basis_error": orthogonality_error,
        "C_real_gram_imaginary_error": reality_error,
    }
    scale = max(1.0, energy, residual, 2 * mass)
    tolerance = RELATIVE_TOLERANCE * scale
    result["inequality_tolerance"] = tolerance
    inequalities = ["combined_margin", "full_residual_bound_margin",
                    "negative_part_scalar_refinement_margin",
                    "kernel_to_V_complement_trace_margin", "V_complement_to_leakage_trace_margin"]
    identities = ["full_residual_identity_error", "first_block_identity_error",
                  "last_block_identity_error", "trace_mass_error"]
    assert all(result[key] >= -tolerance for key in inequalities), (case, weight_name, result)
    assert all(result[key] <= tolerance for key in identities), (case, weight_name, result)
    assert smallest_singular is None or smallest_singular > 1e-9, (case, smallest_singular)
    assert gram_minimum is None or gram_minimum >= -tolerance
    assert orthogonality_error < 1e-12 and reality_error < 1e-12
    assert feature_reconstruction < 1e-12
    assert leakage_u + tolerance >= leakage_v and excess >= 0
    result["all_checks_passed"] = True
    return result


def main():
    rows = []
    compared = ["S_operator_energy", "D_simple_gram_spectral_defect", "L_U", "L_V",
                "operator_target_residual_squared", "combined_margin"]
    for weight in ("uniform", "limiting_cosine"):
        for case in configurations():
            coarse = evaluate(case, weight, COARSE_NODES)
            fine = evaluate(case, weight, FINE_NODES)
            differences = {key: abs(fine[key] - coarse[key]) for key in compared}
            assert max(differences.values()) <= fine["inequality_tolerance"]
            rows.append({"configuration": case, "weight": weight,
                         "fine": fine, "coarse_to_fine_absolute_changes": differences})
    fine = [row["fine"] for row in rows]
    summary = {
        "configurations": len(rows),
        "all_checks_passed": all(row["all_checks_passed"] for row in fine),
        "cases_with_no_simple_features": sum(row["n_simple"] == 0 for row in fine),
        "cases_with_no_pairs": sum(row["k_pairs"] == 0 for row in fine),
        "empty_cases": sum(row["w_dimension"] == 0 for row in fine),
        "minimum_combined_margin": min(row["combined_margin"] for row in fine),
        "maximum_full_residual_identity_error": max(row["full_residual_identity_error"] for row in fine),
        "maximum_first_block_identity_error": max(row["first_block_identity_error"] for row in fine),
        "maximum_last_block_identity_error": max(row["last_block_identity_error"] for row in fine),
        "maximum_quadrature_refinement_change": max(max(row["coarse_to_fine_absolute_changes"].values())
                                                    for row in rows),
        "minimum_nonempty_feature_singular_value": min(row["feature_span_smallest_singular_value"]
                                                       for row in fine if row["w_dimension"]),
        "maximum_feature_condition_number": max(row["feature_span_condition_number"]
                                                 for row in fine if row["w_dimension"]),
    }
    result = {
        "status": "floating-point synthetic diagnostics; not interval-certified or arithmetic evidence",
        "formula_tested": "Delta >= D + 8 L_V + 2 E",
        "full_identity_tested": "Delta = R + 2 E + 2 sum_simple ||P_U f||^2 + 4 L_U + 4 L_V",
        "E_definition": "M - n - 2 dim(U)",
        "seed": SEED,
        "quadrature_nodes": [COARSE_NODES, FINE_NODES],
        "relative_tolerance": RELATIVE_TOLERANCE,
        "method": "Gauss-Legendre Fourier features; realification of C-real features; ordered full-rank QR; no truncation",
        "weight_scope": "uniform and limiting cosine on [-1/2,1/2]; finite Hilbert tests only",
        "python_version": platform.python_version(),
        "numpy_version": np.__version__,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "summary": summary,
        "configurations": rows,
    }
    destination = Path(__file__).with_name("combined-defect-diagnostics.json")
    destination.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
