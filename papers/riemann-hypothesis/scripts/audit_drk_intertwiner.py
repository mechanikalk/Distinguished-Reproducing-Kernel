#!/usr/bin/env python3
"""Falsifiable finite-packet audit of the DRK metric intertwiner.

The audit keeps three logically distinct questions separate:

1. Does the compact CP2 kernel generate a Gram matrix that intertwines an
   explicit compact transport generator with its ordinary adjoint?
2. Can the three-coordinate root action in the RH manuscript preserve any
   positive-definite Gram form away from Re(rho) = 1/2?
3. Does the manuscript provide enough explicit data to evaluate its claimed
   root-to-compact covariance map?  This last question is reported as a data
   requirement because iota_{rho,+} and phi_a are not numerically specified.

This is an audit, not a proof of the manuscript's root-covariance theorem.
"""

from __future__ import annotations

import argparse
import itertools
import math

import numpy as np


def occupations(total: int, modes: int = 3) -> list[tuple[int, ...]]:
    return [
        alpha
        for alpha in itertools.product(range(total + 1), repeat=modes)
        if sum(alpha) == total
    ]


def cp2_feature(z: np.ndarray, degree: int = 3) -> np.ndarray:
    """Normalized Sym^degree(C^3) feature for K_+(z,w)=(Z^*W)^degree."""
    alpha_set = occupations(degree)
    values = []
    for alpha in alpha_set:
        multinomial = math.factorial(degree)
        for entry in alpha:
            multinomial //= math.factorial(entry)
        monomial = np.prod(z ** np.asarray(alpha))
        values.append(math.sqrt(multinomial) * monomial)
    return np.asarray(values, dtype=np.complex128)


def symmetric_power_generator(x: np.ndarray, degree: int = 3) -> np.ndarray:
    """Bosonic degree-three representation dGamma(x) on Sym^3(C^3)."""
    alpha_set = occupations(degree)
    index = {alpha: position for position, alpha in enumerate(alpha_set)}
    result = np.zeros((len(alpha_set), len(alpha_set)), dtype=np.complex128)

    for source_position, source in enumerate(alpha_set):
        source = np.asarray(source, dtype=int)
        for i in range(3):
            for j in range(3):
                if source[j] == 0:
                    continue
                target = source.copy()
                target[j] -= 1
                target[i] += 1
                if i == j:
                    amplitude = source[j]
                else:
                    amplitude = math.sqrt(source[j] * (source[i] + 1))
                result[index[tuple(target)], source_position] += x[i, j] * amplitude
    return result


def relative_norm(matrix: np.ndarray, scale: np.ndarray) -> float:
    denominator = max(np.linalg.norm(scale), np.finfo(float).eps)
    return float(np.linalg.norm(matrix) / denominator)


def compact_kernel_test(seed: int, time: float) -> dict[str, float]:
    """Test G H = H^* G on a nonorthogonal packet of CP2 kernel sections."""
    rng = np.random.default_rng(seed)

    hermitian = np.array(
        [
            [1.0, 1.0 + 0.2j, -0.3 + 0.7j],
            [1.0 - 0.2j, -0.4, 0.5 - 0.6j],
            [-0.3 - 0.7j, 0.5 + 0.6j, -0.6],
        ],
        dtype=np.complex128,
    )
    hermitian -= np.trace(hermitian) * np.eye(3) / 3.0
    x_fundamental = 1j * hermitian
    x_compact = symmetric_power_generator(x_fundamental)
    h_compact = 1j * x_compact

    # Ten generic projective nodes form a nonorthogonal kernel-section basis.
    nodes = []
    for _ in range(10):
        affine = 0.45 * (rng.normal(size=2) + 1j * rng.normal(size=2))
        nodes.append(np.asarray([1.0, affine[0], affine[1]], dtype=np.complex128))
    synthesis = np.column_stack([cp2_feature(node) for node in nodes])
    gram = synthesis.conj().T @ synthesis

    h_packet = np.linalg.solve(synthesis, h_compact @ synthesis)
    generator_defect = gram @ h_packet - h_packet.conj().T @ gram

    eigenvalues, eigenvectors = np.linalg.eigh(h_compact)
    u_compact = (
        eigenvectors
        @ np.diag(np.exp(-1j * time * eigenvalues))
        @ eigenvectors.conj().T
    )
    u_packet = np.linalg.solve(synthesis, u_compact @ synthesis)
    transport_defect = u_packet.conj().T @ gram @ u_packet - gram

    return {
        "gram_min_eigenvalue": float(np.linalg.eigvalsh(gram)[0]),
        "gram_condition_number": float(np.linalg.cond(gram)),
        "generator_relative_defect": relative_norm(generator_defect, gram @ h_packet),
        "transport_relative_defect": relative_norm(transport_defect, gram),
    }


def root_packet_test(offset: float, gamma: float, time: float) -> dict[str, float]:
    """Evaluate the manuscript's diagonal three-coordinate root action."""
    rho = 0.5 + offset + 1j * gamma
    chi = np.exp(time * (rho - 0.5))
    transport = np.diag(
        [
            chi,
            1.0 / np.conjugate(chi),
            np.conjugate(chi) / chi,
        ]
    )
    generator = np.diag(
        [
            offset + 1j * gamma,
            -offset + 1j * gamma,
            -2j * gamma,
        ]
    )
    h_root = 1j * generator

    # Identity is a representative positive Gram form on the critical line.
    gram = np.eye(3, dtype=np.complex128)
    generator_defect = gram @ h_root - h_root.conj().T @ gram
    transport_defect = transport.conj().T @ gram @ transport - gram

    # These diagonal equations hold for every Hermitian Gram matrix.  Since a
    # positive Gram matrix has g_11,g_22 > 0, either one forces offset=0.
    obstruction_11 = 2.0 * abs(offset)
    obstruction_22 = 2.0 * abs(offset)

    return {
        "offset": offset,
        "gamma": gamma,
        "generator_defect_norm": float(np.linalg.norm(generator_defect)),
        "transport_defect_norm": float(np.linalg.norm(transport_defect)),
        "positive_gram_obstruction_11": obstruction_11,
        "positive_gram_obstruction_22": obstruction_22,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=20260827)
    parser.add_argument("--time", type=float, default=0.37)
    parser.add_argument("--gamma", type=float, default=14.134725141734693)
    parser.add_argument(
        "--offsets",
        type=float,
        nargs="*",
        default=[0.0, 1e-8, 0.05, -0.2],
        help="Values of Re(rho)-1/2.",
    )
    args = parser.parse_args()

    compact = compact_kernel_test(args.seed, args.time)
    print("CP2 KERNEL PACKET")
    for key, value in compact.items():
        print(f"  {key:32s} {value:.12e}")

    print("\nROOT PACKET")
    for offset in args.offsets:
        result = root_packet_test(offset, args.gamma, args.time)
        print(
            "  x={offset:+.8e}  ||D_H||={generator_defect_norm:.8e}  "
            "||D_U||={transport_defect_norm:.8e}  "
            "diag-obstruction=({positive_gram_obstruction_11:.8e},"
            "{positive_gram_obstruction_22:.8e})".format(**result)
        )

    print("\nMANUSCRIPT-SPECIFIC COVARIANCE")
    print("  NOT EVALUABLE FROM THE CURRENT FORMULAS")
    print("  Required: coordinates for iota_{rho,+}, the node map phi_a,")
    print("  and U_C(a) on the same finite kernel-response packet.")
    print("  Then evaluate E=U_C(a)iota-iota W_rho(a) directly.")


if __name__ == "__main__":
    main()
