#!/usr/bin/env python3
"""Operator-first audit for the CH2/CP2 compact-dual RH construction.

The compact calculation is exact up to floating-point diagonalization.  The
filtered Weil calculation is a finite Galerkin diagnostic imported from the
existing contractivity audit; it is not a proof of positivity.
"""

from __future__ import annotations

import argparse
from collections import Counter

import numpy as np

from audit_drk_intertwiner import occupations, symmetric_power_generator
from audit_contractivity import defect_matrix


def compact_operator() -> tuple[np.ndarray, Counter[int]]:
    fundamental = np.diag([-1.0, 0.0, 1.0]).astype(np.complex128)
    compact = 1j * symmetric_power_generator(-1j * fundamental)
    weights = Counter(
        int(alpha[2] - alpha[0])
        for alpha in occupations(total=3)
    )
    return compact, weights


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--dimension", type=int, default=18)
    parser.add_argument("--xi-max", type=float, default=1000.0)
    parser.add_argument("--xi-points", type=int, default=160001)
    parser.add_argument("--cutoffs", type=float, nargs="*", default=[1, 2, 4, 6, 8])
    args = parser.parse_args()

    operator, weights = compact_operator()
    eigenvalues = np.linalg.eigvalsh(operator)
    hermitian_defect = np.linalg.norm(operator - operator.conj().T)

    print("BARE COMPACT KERNEL OPERATOR")
    print(f"  rank / carrier dimension       {operator.shape[0]}")
    print(f"  Hermitian defect               {hermitian_defect:.12e}")
    print(f"  weights with multiplicity      {dict(sorted(weights.items()))}")
    print(f"  numerical eigenvalues          {np.array2string(eigenvalues, precision=8)}")
    print("  characteristic polynomial      lambda^2 (lambda^2-1)^2")
    print("                                 * (lambda^2-4) (lambda^2-9)")
    print("  arithmetic determinant match   IMPOSSIBLE (finite versus infinite zeros)")

    print("\nFILTERED INFINITE RESPONSE DIAGNOSTIC")
    for cutoff in args.cutoffs:
        defect, _arch, _endpoint, _adjacency, edges = defect_matrix(
            cutoff, args.dimension, args.xi_max, args.xi_points
        )
        spectrum = np.linalg.eigvalsh(defect)
        print(
            f"  X={cutoff:4.1f} dim={args.dimension:2d} edges={len(edges):4d} "
            f"lambda_min={spectrum[0]: .8e} lambda_max={spectrum[-1]: .8e}"
        )

    print("\nVERDICT")
    print("  The operator-first compact step is positive and self-adjoint but finite.")
    print("  The infinite arithmetic step reduces to positivity of G_X-M_X for every X.")
    print("  Finite Galerkin positivity is evidence only; an analytic factorization is required.")


if __name__ == "__main__":
    main()
