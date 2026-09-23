#!/usr/bin/env python3
"""Galerkin audit of the filtered DRK contractivity defect.

The script evaluates G_X - M_X on the first Dirichlet sine modes of
I_X=(-X/2,X/2).  It is a numerical diagnostic, not a proof.
"""

from __future__ import annotations

import argparse
import math

import numpy as np


EULER_GAMMA = 0.5772156649015328606


def digamma(z: np.ndarray) -> np.ndarray:
    """Vectorized complex digamma using recurrence and an asymptotic series."""
    w = np.asarray(z, dtype=np.complex128)
    out = np.zeros_like(w)
    for _ in range(24):
        out -= 1.0 / w
        w += 1.0
    inv = 1.0 / w
    inv2 = inv * inv
    out += np.log(w) - 0.5 * inv
    coeffs = (
        -1.0 / 12.0,
        1.0 / 120.0,
        -1.0 / 252.0,
        1.0 / 240.0,
        -1.0 / 132.0,
        691.0 / 32760.0,
        -1.0 / 12.0,
    )
    power = inv2
    for coefficient in coeffs:
        out += coefficient * power
        power *= inv2
    return out


def primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = False
    return np.flatnonzero(sieve).tolist()


def gaussian_prime_ideal_norms(max_norm: int) -> list[tuple[int, int]]:
    """Return (norm, multiplicity) for prime ideals of Z[i]."""
    result: list[tuple[int, int]] = []
    for p in primes_up_to(max_norm):
        if p == 2:
            result.append((2, 1))
        elif p % 4 == 1:
            result.append((p, 2))
        elif p * p <= max_norm:
            result.append((p * p, 1))
    return sorted(result)


def prime_power_edges(cutoff: float) -> list[tuple[float, float]]:
    """Return (x_e, ell_p) with x_e=m*log N(p) <= cutoff."""
    max_norm = int(math.floor(math.exp(cutoff) + 1e-12))
    edges: list[tuple[float, float]] = []
    for norm, multiplicity in gaussian_prime_ideal_norms(max_norm):
        ell = math.log(norm)
        for m in range(1, int(math.floor(cutoff / ell + 1e-12)) + 1):
            edges.extend([(m * ell, ell)] * multiplicity)
    return sorted(edges)


def sine_fourier(n: np.ndarray, xi: np.ndarray, cutoff: float) -> np.ndarray:
    """Fourier transforms of normalized Dirichlet sine modes on I_X."""
    a = n[None, :] * math.pi / cutoff
    x = xi[:, None]
    left = x - a
    right = x + a

    def exp_quotient(k: np.ndarray) -> np.ndarray:
        value = np.empty_like(k, dtype=np.complex128)
        small = np.abs(k) < 1e-10
        value[small] = 1j * cutoff
        value[~small] = -np.expm1(-1j * k[~small] * cutoff) / k[~small]
        return value

    integral = 0.5 * (exp_quotient(right) - exp_quotient(left))
    phase = np.exp(0.5j * cutoff * x)
    return math.sqrt(2.0 / cutoff) * phase * integral


def endpoint_vector(n: np.ndarray, cutoff: float, sign: float) -> np.ndarray:
    nodes, weights = np.polynomial.legendre.leggauss(500)
    t = 0.5 * cutoff * nodes
    weights = 0.5 * cutoff * weights
    modes = math.sqrt(2.0 / cutoff) * np.sin(
        np.outer(t + 0.5 * cutoff, n * math.pi / cutoff)
    )
    return (weights * np.exp(sign * t / 2.0)) @ modes


def translation_overlap(n: np.ndarray, cutoff: float, shift: float) -> np.ndarray:
    """Matrix <phi_j,tau_shift phi_k> for a positive shift."""
    width = cutoff - shift
    if width <= 0:
        return np.zeros((len(n), len(n)))
    nodes, weights = np.polynomial.legendre.leggauss(220)
    lo = -0.5 * cutoff + shift
    hi = 0.5 * cutoff
    t = 0.5 * (hi - lo) * nodes + 0.5 * (hi + lo)
    weights = 0.5 * (hi - lo) * weights
    scale = math.sqrt(2.0 / cutoff)
    left = scale * np.sin(np.outer(t + 0.5 * cutoff, n * math.pi / cutoff))
    right = scale * np.sin(
        np.outer(t - shift + 0.5 * cutoff, n * math.pi / cutoff)
    )
    return left.T @ (weights[:, None] * right)


def defect_matrix(cutoff: float, dimension: int, xi_max: float, xi_points: int):
    n = np.arange(1, dimension + 1, dtype=float)
    xi = np.linspace(-xi_max, xi_max, xi_points)
    transforms = sine_fourier(n, xi, cutoff)
    w_gamma = 2.0 * np.real(digamma(0.5 + 1j * xi)) - 2.0 * math.log(math.pi)
    step = xi[1] - xi[0]
    quadrature = np.full_like(xi, step)
    quadrature[[0, -1]] *= 0.5
    weighted = (quadrature * w_gamma)[:, None] * transforms
    arch = (np.conjugate(transforms).T @ weighted).real / (2.0 * math.pi)

    a_plus = endpoint_vector(n, cutoff, 1.0)
    a_minus = endpoint_vector(n, cutoff, -1.0)
    endpoint = np.outer(a_plus, a_minus) + np.outer(a_minus, a_plus)

    adjacency = np.zeros((dimension, dimension))
    edges = prime_power_edges(cutoff)
    for shift, ell in edges:
        overlap = translation_overlap(n, cutoff, shift)
        adjacency += ell * math.exp(-shift / 2.0) * (overlap + overlap.T)

    defect = arch + endpoint - adjacency
    defect = 0.5 * (defect + defect.T)
    return defect, arch, endpoint, adjacency, edges


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("cutoffs", nargs="*", type=float, default=[1.0, 2.0, 4.0, 6.0])
    parser.add_argument("--dimension", type=int, default=14)
    parser.add_argument("--xi-max", type=float, default=900.0)
    parser.add_argument("--xi-points", type=int, default=120001)
    args = parser.parse_args()

    for cutoff in args.cutoffs:
        defect, arch, endpoint, adjacency, edges = defect_matrix(
            cutoff, args.dimension, args.xi_max, args.xi_points
        )
        eigenvalues = np.linalg.eigvalsh(defect)
        print(
            f"X={cutoff:5.2f} dim={args.dimension:2d} edges={len(edges):4d} "
            f"lambda_min={eigenvalues[0]: .8e} "
            f"lambda_max={eigenvalues[-1]: .8e} "
            f"norms=({np.linalg.norm(arch):.3e},"
            f"{np.linalg.norm(endpoint):.3e},{np.linalg.norm(adjacency):.3e})"
        )


if __name__ == "__main__":
    main()
