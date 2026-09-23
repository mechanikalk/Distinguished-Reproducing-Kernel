#!/usr/bin/env python3
"""Joint Gram diagnostic for the first complete Gaussian prime window.

No zeta zeros, primality routine, fitted spectral values, or square root of
the desired residual is used. The Gamma integral is evaluated by its exact
sine-basis resolvent expansion, with a bound on the omitted exponential
series. Floating-point errors are NOT interval-certified.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import numpy as np


EULER_GAMMA = 0.577215664901532860606512090082402431
ALPHA = 2 * EULER_GAMMA + 4 * math.log(2) + 2 * math.log(math.pi)
# (prime-power norm, prime-ideal log norm, prime-ideal multiplicity)
EDGE_DATA = ((2, 2, 1), (4, 2, 1), (5, 5, 2), (8, 2, 1), (9, 9, 1))


def digamma(z: np.ndarray) -> np.ndarray:
    """Recurrence/asymptotic evaluation; copy input to avoid mutation."""
    w = np.array(z, dtype=np.complex128, copy=True)
    out = np.zeros_like(w)
    for _ in range(32):
        out -= 1 / w
        w += 1
    inv = 1 / w
    out += np.log(w) - inv / 2
    power = inv * inv
    for coefficient in (-1/12, 1/120, -1/252, 1/240, -1/132, 691/32760, -1/12):
        out += coefficient * power
        power *= inv * inv
    return out


def edges(cutoff: float) -> list[tuple[int, float, int]]:
    if not 0 < cutoff < math.log(13):
        raise ValueError("This fixed arithmetic packet requires 0 < X < log(13).")
    return [(norm, math.log(base), multiplicity)
            for norm, base, multiplicity in EDGE_DATA
            if math.log(norm) <= cutoff]


def overlap(cutoff: float, dimension: int, shift: float) -> np.ndarray:
    """Exact trigonometric integral of <phi_m, tau_shift phi_n>."""
    if shift >= cutoff:
        return np.zeros((dimension, dimension))
    k = np.arange(1, dimension + 1) * math.pi / cutoff
    width = cutoff - shift
    midpoint = (cutoff + shift) / 2
    minus = k[:, None] - k[None, :]
    plus = k[:, None] + k[None, :]
    first = width * np.cos(minus * midpoint + k[None, :] * shift)
    first *= np.sinc(minus * width / (2 * math.pi))
    second = width * np.cos(plus * midpoint - k[None, :] * shift)
    second *= np.sinc(plus * width / (2 * math.pi))
    return (first - second) / cutoff


def endpoints(cutoff: float, dimension: int) -> tuple[np.ndarray, np.ndarray]:
    k = np.arange(1, dimension + 1) * math.pi / cutoff
    parity = (-1.0) ** np.arange(1, dimension + 1)
    vectors = []
    for sign in (1, -1):
        vector = math.sqrt(2 / cutoff) * math.exp(-sign * cutoff / 4)
        vector = vector * k * (1 - parity * math.exp(sign * cutoff / 2))
        vectors.append(vector / (k * k + 0.25))
    return vectors[0], vectors[1]


def gamma_matrix(cutoff: float, dimension: int, terms: int = 48):
    """Full real-line Gamma form, without a Fourier-frequency cutoff.

    The non-exponential part of the half-integer resolvent sum is evaluated
    in closed form. Only an exponentially convergent boundary correction is
    truncated. Returns a symmetric matrix and an analytic tail norm bound.
    """
    if cutoff <= 0 or dimension < 1 or terms < 1:
        raise ValueError("Positive cutoff, dimension, and term count required.")
    k = np.arange(1, dimension + 1) * math.pi / cutoff
    parity = (-1.0) ** np.arange(1, dimension + 1)
    same_parity = parity[:, None] == parity[None, :]
    s = math.pi * np.tanh(math.pi * k) / (2 * k)
    denominator = k[None, :] ** 2 - k[:, None] ** 2
    quotient = np.zeros_like(denominator)
    np.divide(s[:, None] - s[None, :], denominator,
              out=quotient, where=denominator != 0)
    sech2 = 4 * np.exp(-2 * math.pi * k) / (1 + np.exp(-2 * math.pi * k)) ** 2
    np.fill_diagonal(quotient, math.pi * np.tanh(math.pi * k) / (4 * k**3)
                     - math.pi**2 * sech2 / (4 * k**2))
    boundary = 4 / cutoff * np.outer(k, k) * quotient * same_parity
    a = np.arange(terms) + 0.5
    vectors = k[None, :] / (a[:, None] ** 2 + k[None, :] ** 2)
    exponential = vectors.T @ (np.exp(-a * cutoff)[:, None] * vectors)
    exponential *= 4 / cutoff * parity[:, None] * same_parity
    w = 2 * (digamma(0.5 + 1j * k).real - math.log(math.pi))
    matrix = np.diag(w) - boundary + exponential
    first_omitted = terms + 0.5
    tail_bound = (4 / cutoff * float(k @ k) / first_omitted**4
                  * math.exp(-first_omitted * cutoff) / (-math.expm1(-cutoff)))
    return (matrix + matrix.T) / 2, tail_bound


def blocks(cutoff: float, dimension: int, terms: int = 48):
    arch, tail = gamma_matrix(cutoff, dimension, terms)
    a_plus, a_minus = endpoints(cutoff, dimension)
    adjacency = np.zeros((dimension, dimension))
    anchor = 0.0
    edge_contributions = {}
    for norm, ell, multiplicity in edges(cutoff):
        shifted = overlap(cutoff, dimension, math.log(norm))
        component = multiplicity * ell / math.sqrt(norm) * (shifted + shifted.T)
        adjacency += component
        anchor += multiplicity * ell * (1 + 1 / norm)
        edge_contributions[str(norm)] = float(np.linalg.norm(component, 2))
    endpoint_sum = np.outer(a_plus + a_minus, a_plus + a_minus)
    endpoint_diag = np.outer(a_plus, a_plus) + np.outer(a_minus, a_minus)
    endpoint_cross = np.outer(a_plus, a_minus) + np.outer(a_minus, a_plus)
    g = arch + (ALPHA + anchor) * np.eye(dimension) + endpoint_sum
    m = (ALPHA + anchor) * np.eye(dimension) + adjacency + endpoint_diag
    q = arch + endpoint_cross - adjacency
    return g, m, (q + q.T) / 2, tail, edge_contributions


def diagnostic(cutoff: float, dimension: int, terms: int):
    g, m, q, tail, components = blocks(cutoff, dimension, terms)
    eig_q = np.linalg.eigvalsh(q)
    eig_g, vectors = np.linalg.eigh(g)
    if eig_g[0] <= 0:
        raise ArithmeticError("Numerical G block is not positive definite.")
    inverse_root_g = (vectors / np.sqrt(eig_g)) @ vectors.T
    relative = inverse_root_g @ m @ inverse_root_g
    relative = (relative + relative.T) / 2
    max_relative = float(np.linalg.eigvalsh(relative)[-1])
    joint = np.block([[g, m], [m, m]])
    # This invertible congruence tests the full mixed block, without a
    # Cholesky or spectral square root of Q and without clipping eigenvalues.
    ident = np.eye(dimension)
    zero = np.zeros_like(ident)
    change = np.block([[ident, zero], [-ident, ident]])
    diagonal = np.block([[q, zero], [zero, m]])
    parity = (-1.0) ** np.arange(1, dimension + 1)
    cross_parity = parity[:, None] != parity[None, :]
    return {
        "cutoff": cutoff, "dimension": dimension, "gamma_series_terms": terms,
        "lambda_min_Q": float(eig_q[0]), "lambda_max_Q": float(eig_q[-1]),
        "gamma_exponential_tail_norm_bound": tail,
        "lambda_max_G_inverse_half_M_G_inverse_half": max_relative,
        "largest_admissible_cross_coefficient_diagnostic": 1 / math.sqrt(max_relative),
        "actual_cross_coefficient": 1.0,
        "G_minus_M_identity_error": float(np.linalg.norm(g - m - q, 2)),
        "joint_congruence_error": float(np.linalg.norm(change.T @ joint @ change - diagonal, 2)),
        "cross_parity_error": float(np.linalg.norm(q * cross_parity, 2)),
        "edge_adjacency_norms": components,
        "arithmetic_zeros_used": False,
        "positivity_enforced": False,
        "roundoff_certified": False,
        "compact_kernel_cross_map_constructed": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=float, default=math.log(10))
    parser.add_argument("--dimensions", nargs="+", type=int, default=[2, 4, 8, 12, 18, 24])
    parser.add_argument("--terms", type=int, default=48)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if any(d < 1 for d in args.dimensions) or args.terms < 1:
        parser.error("dimensions and terms must be positive")
    rows = [diagnostic(args.cutoff, d, args.terms) for d in args.dimensions]
    for row in rows:
        print(f"X={row['cutoff']:.12f} dim={row['dimension']:2d} "
              f"min(Q)={row['lambda_min_Q']:.10e} "
              f"max(M/G)={row['lambda_max_G_inverse_half_M_G_inverse_half']:.12g} "
              f"tail<={row['gamma_exponential_tail_norm_bound']:.2e}")
    print("No positivity enforcement; no arithmetic zeros; floating-point diagnostics only.")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps({"results": rows}, indent=2) + "\n")


if __name__ == "__main__":
    main()
