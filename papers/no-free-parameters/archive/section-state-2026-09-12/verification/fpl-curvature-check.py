#!/usr/bin/env python3
"""Exact rational curvature verification for the normalized FPL CH^2 model.

Run with any Python 3 standard library; no third-party packages are needed.
Basis: (A, X, Y, Z), orthonormal, with JA=Z and JX=Y.
Curvature convention:
    R(U,V)W = nabla_U nabla_V W - nabla_V nabla_U W - nabla_[U,V] W.
Sectional curvature of an orthonormal pair is <R(U,V)V,U>.

This checks the stated normalized metric Lie algebra, not the existence of
a DRK closure realization or derivation of that metric from a kernel.
"""

from fractions import Fraction
from itertools import product


def verify():
    dim = 4
    zero = Fraction(0)
    structure = [
        [[zero for _ in range(dim)] for _ in range(dim)]
        for _ in range(dim)
    ]

    def bracket(i, j, k, value):
        structure[i][j][k] = Fraction(value)
        structure[j][i][k] = -Fraction(value)

    bracket(0, 1, 1, Fraction(1, 2))
    bracket(0, 2, 2, Fraction(1, 2))
    bracket(0, 3, 3, 1)
    bracket(1, 2, 3, 1)

    complex_structure = [[0 for _ in range(dim)] for _ in range(dim)]
    complex_structure[3][0] = 1
    complex_structure[0][3] = -1
    complex_structure[2][1] = 1
    complex_structure[1][2] = -1

    # Koszul: 2 <nabla_i e_j,e_k> = c_ij^k - c_jk^i + c_ki^j.
    connection = [
        [[zero for _ in range(dim)] for _ in range(dim)]
        for _ in range(dim)
    ]
    for i, j, k in product(range(dim), repeat=3):
        connection[i][j][k] = (
            structure[i][j][k]
            - structure[j][k][i]
            + structure[k][i][j]
        ) / 2

    curvature = {}
    mismatches = []
    for i, j, k, ell in product(range(dim), repeat=4):
        computed = sum(
            connection[j][k][m] * connection[i][m][ell]
            - connection[i][k][m] * connection[j][m][ell]
            - structure[i][j][m] * connection[m][k][ell]
            for m in range(dim)
        )
        expected = -Fraction(1, 4) * (
            int(j == k) * int(i == ell)
            - int(i == k) * int(j == ell)
            + complex_structure[k][j] * complex_structure[ell][i]
            - complex_structure[k][i] * complex_structure[ell][j]
            - 2 * complex_structure[j][i] * complex_structure[ell][k]
        )
        curvature[i, j, k, ell] = computed
        if computed != expected:
            mismatches.append((i, j, k, ell, computed, expected))

    if mismatches:
        raise AssertionError(f"Curvature mismatches: {mismatches}")

    print("Normalized FPL metric Lie algebra: exact rational verification")
    print("Basis: (A, X, Y, Z), orthonormal")
    print("Brackets: [A,X]=X/2, [A,Y]=Y/2, [A,Z]=Z, [X,Y]=Z")
    print("Complex structure: JA=Z, JZ=-A, JX=Y, JY=-X")
    print("R(U,V)W = nabla_U nabla_V W - nabla_V nabla_U W - nabla_[U,V] W")
    print("Sectional convention: <R(U,V)V,U> for orthonormal U,V")
    print(f"Curvature tensor components checked: {dim ** 4}")
    print(f"Mismatches: {len(mismatches)}")
    print(f"Holomorphic plane (A,Z): {curvature[0,3,3,0]}")
    print(f"Holomorphic plane (X,Y): {curvature[1,2,2,1]}")
    print(f"Totally real plane (A,X): {curvature[0,1,1,0]}")
    print("PASS: the full tensor is the complex space-form tensor with HSC -1.")
    print("Scope: verifies the normalized metric model; no closure-existence claim.")


if __name__ == "__main__":
    verify()
