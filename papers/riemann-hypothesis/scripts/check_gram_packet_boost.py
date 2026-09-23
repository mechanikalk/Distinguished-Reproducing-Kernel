"""Check moving Gram packets, fixed-span compression, and closed packet flows.

The exact two-node example has identical normalized CH2 and CP2 kernel
Gram matrices. All examples use declared nodes, not arithmetic zeros.
"""

from fractions import Fraction as F
import json

import numpy as np


def require(name, actual, expected, tolerance=3e-11):
    error = float(np.linalg.norm(np.asarray(actual)-np.asarray(expected)))
    assert error <= tolerance*(1+np.linalg.norm(expected)), (name, error)
    return error


def hermitian(a):
    return (a+a.conj().T)/2


def kernel(x, y, sign=-1):
    return (1+sign*x@y.conj().T)**(3*sign)


def gram(x, y=None, sign=-1):
    if y is None:
        y = x
    nx = (1+sign*np.sum(abs(x)**2, axis=1))**(3*sign)
    ny = (1+sign*np.sum(abs(y)**2, axis=1))**(3*sign)
    return kernel(x, y, sign)/np.sqrt(nx[:, None]*ny[None, :])


def phi(x, t):
    c, s = np.cosh(t), np.sinh(t)
    j = s*x[:, 0]+c
    return np.column_stack(((c*x[:, 0]+s)/j, x[:, 1]/j)), j


def transport(x, t):
    G = gram(x)
    moved_forward, j = phi(x, t)
    norm = (1-np.sum(abs(x)**2, axis=1))**-3
    M = kernel(moved_forward, x)/(j[:, None]**3*np.sqrt(norm[:, None]*norm[None, :]))
    W = np.linalg.solve(G, M)
    loss = hermitian(G-M.conj().T@W)
    return G, M, W, loss


def check_packet(name, x, t, overlaps):
    x = np.asarray(x, dtype=complex)
    G, M, W, loss = transport(x, t)
    assert np.linalg.eigvalsh(G).min() > 1e-7
    moved, endpoint = phi(x, -t)
    phases = (endpoint/abs(endpoint))**3
    moving_G = phases.conj()[:, None]*gram(moved)*phases[None, :]
    moving_error = require("moving Gram", moving_G, G)
    direct_cross = gram(x, moved)*phases[None, :]
    require("cross Gram orientation", M, direct_cross)
    require("compression norm identity", W.conj().T@G@W+loss, G)
    eigenloss = np.linalg.eigvalsh(loss)
    assert eigenloss.min() >= -1e-10
    rank = int(np.count_nonzero(eigenloss > 1e-9))
    assert rank == len(x)-overlaps, (name, rank, eigenloss)
    _, _, W2, _ = transport(x, 2*t)
    group_defect = float(np.linalg.norm(W2-W@W))
    assert group_defect > 1e-7
    # Build a Gram matrix of the actual residual kernel combinations.
    combined_G = np.block([[G, M], [M.conj().T, G]])
    coefficients = np.vstack((-W, np.eye(len(x))))
    require("actual residual Gram", coefficients.conj().T@combined_G@coefficients, loss)
    # A moving frame keeps eigenvalues; it is not a fixed invariant subspace.
    require("moving Gram eigenvalues", np.linalg.eigvalsh(gram(moved)), np.linalg.eigvalsh(G))
    result = {"name": name, "nodes": [[[z.real, z.imag] for z in row] for row in x],
              "t": float(t), "overlap_count": overlaps, "residual_rank": rank,
              "residual_eigenvalues": eigenloss.tolist(),
              "moving_gram_error": moving_error, "composition_defect_norm": group_defect,
              "gram_eigenvalues": np.linalg.eigvalsh(G).tolist()}
    print(f"{name}: moving Gram error {moving_error:.3e}; residual rank {rank}; "
          f"composition defect {group_defect:.9g}")
    return result


def exact_dual_pair():
    a, b = F(64, 125), F(512, 4913)
    loss = (1-b)*(1+b-2*a*a)/(1-a*a)
    determinant = (a*a-b)/(1-a*a)
    assert loss > 0 and 0 < determinant < 1
    x = np.array([[-1/3, 0], [1/3, 0]], dtype=complex)
    G, _, W, measured_loss = transport(x, np.log(2))
    require("matched CH2/CP2 Gram", gram(x, sign=1), G)
    require("two-node exact Gram", G, [[1, float(a)], [float(a), 1]])
    require("exact rank-one loss", measured_loss, np.diag([float(loss), 0]))
    require("exact determinant of compression", np.linalg.det(W), float(determinant))
    require("one retained column", W[:, 1], [1, 0])
    moved, _ = phi(x, -np.log(2))
    require("exact moved nodes", moved, [[-7/9, 0], [-1/3, 0]])
    # Centering the Gram operator gives a genuine closed determinant-one flow.
    a_float = float(a)
    A = G-np.eye(2)
    sigma = np.array([[0, 1], [1, 0]])
    # The compressed infinitesimal boost is a second, distinct closed flow.
    rapidity = np.arctanh(x[:, 0].real)
    difference = rapidity[:, None]-rapidity[None, :]
    M1 = -3*G*np.tanh(difference)
    M2 = 3*G*(4*np.tanh(difference)**2-1)
    B = np.linalg.solve(G, M1)
    D = hermitian(-M2-B.conj().T@G@B)
    assert np.linalg.eigvalsh(D).min() > 0
    omega = np.sqrt(-np.trace(B@B).real/2)
    require("compressed generator metric skew symmetry", B.conj().T@G+G@B, np.zeros((2, 2)))
    require("compressed generator centered trace", np.trace(B), 0)
    require("compressed generator square", B@B, -omega**2*np.eye(2))
    for t in [0.1, 0.4, 0.8]:
        V = np.cos(a_float*t)*np.eye(2)+1j*np.sin(a_float*t)*sigma
        expB = np.cos(omega*t)*np.eye(2)+np.sin(omega*t)/omega*B
        for label, flow in [("Gram", V), ("compressed generator", expB)]:
            require(f"{label} positive metric", flow.conj().T@G@flow, G)
            require(f"{label} determinant one", np.linalg.det(flow), 1)
        _, _, compressed, _ = transport(x, t)
        assert np.linalg.norm(compressed-V) > 1e-4
        assert np.linalg.norm(compressed-expB) > 1e-4
    t = 1e-4
    _, _, compressed, _ = transport(x, t)
    expB = np.cos(omega*t)*np.eye(2)+np.sin(omega*t)/omega*B
    remainder = np.linalg.norm(compressed-expB+0.5*t*t*np.linalg.solve(G, D))
    assert remainder < 20*t**3
    result = {"a": str(a), "b": str(b), "rank_one_loss_exact": str(loss),
              "rank_one_loss": float(loss), "compression_det_exact": str(determinant),
              "compression_det": float(determinant), "centered_gram_eigenvalues": [-float(a), float(a)],
              "infinitesimal_loss_eigenvalues": np.linalg.eigvalsh(D).tolist(),
              "compressed_generator_frequencies": [-float(omega), float(omega)],
              "second_order_remainder": float(remainder)}
    print(f"Exact matched pair: loss={loss} = {float(loss):.12g}; "
          f"det(compression)={determinant} = {float(determinant):.12g}")
    print("Both closed finite flows preserve Gram and determinant one; neither equals the compressed boost")
    return result


if __name__ == "__main__":
    cases = [
        ("one origin node", [[0, 0]], 0.5, 0),
        ("matched compact-dual pair", [[-1/3, 0], [1/3, 0]], np.log(2), 1),
        ("three-node orbit chain", [[-0.6, 0], [0, 0], [0.6, 0]], np.log(2), 2),
        ("three generic complex nodes", [[0.1+0.12j, 0.03], [-0.3+0.05j, 0.11j],
                                          [0.04-0.2j, 0.24]], 0.37, 0),
    ]
    results = [check_packet(*case) for case in cases]
    origin = transport(np.array([[0, 0]], dtype=complex), 0.5)
    require("origin compressed scalar", origin[2], [[1/np.cosh(0.5)**3]])
    require("origin lost squared norm", origin[3], [[1-1/np.cosh(0.5)**6]])
    exact = exact_dual_pair()
    with open("gram-packet-check-results.json", "w") as output:
        json.dump({"packets": results, "exact_dual_pair": exact,
                   "scope": "Geometric packet tests, not arithmetic zero-location tests"}, output, indent=2)
        output.write("\n")
    print("All checks passed. Results are in gram-packet-check-results.json")
