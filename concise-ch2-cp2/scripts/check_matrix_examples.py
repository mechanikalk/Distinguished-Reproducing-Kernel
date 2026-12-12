#!/usr/bin/env python3
"""Exact geometric matrix checks in complex dimensions 1, 2 and 3.

Checks SU(n,1) matrices, their affine Jacobians, and Bergman coefficient
covariance. No Hilbert measure, reproducing integral, or DRK action is chosen.
Finite probes supplement the general algebraic derivation in matrix-examples.md.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

from check_ball_family import ZERO, ONE, add, conj, determinant, div, mul, neg, scale

ROOT = Path(__file__).resolve().parents[1]


def total(values):
    out = ZERO
    for value in values:
        out = add(out, value)
    return out


def power(value, exponent):
    if exponent < 0:
        return div(ONE, power(value, -exponent))
    out = ONE
    for _ in range(exponent):
        out = mul(out, value)
    return out


def encode(value):
    return {"real": str(value[0]), "imag": str(value[1])}


def identity(d):
    return [[ONE if i == j else ZERO for j in range(d)] for i in range(d)]


def matmul(a, b):
    return [[total(mul(a[i][k], b[k][j]) for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def dagger(a):
    return [[conj(a[j][i]) for j in range(len(a))] for i in range(len(a[0]))]


def boost(n):
    out = identity(n + 1)
    out[0][0] = out[n][n] = (Q(5, 4), Q(0))
    out[0][n] = out[n][0] = (Q(3, 4), Q(0))
    return out


def rotation(n):
    out = identity(n + 1)
    u = (Q(3, 5), Q(4, 5))
    out[0][0], out[n][n] = u, conj(u)
    return out


def pair_base(z, w):
    return add(ONE, neg(total(mul(a, conj(b)) for a, b in zip(z, w))))


def kernel_shape(z, w):
    return power(pair_base(z, w), -(len(z) + 1))


def fractional_action(matrix, z):
    n = len(z)
    lift = [*z, ONE]
    image = [total(mul(a, b) for a, b in zip(row, lift)) for row in matrix]
    denominator = image[n]
    assert denominator != ZERO
    point = [div(value, denominator) for value in image[:n]]
    # Differentiate the quotient directly, rather than using the determinant formula.
    derivative = [[div(add(mul(matrix[i][j], denominator),
                           neg(mul(image[i], matrix[n][j]))), power(denominator, 2))
                   for j in range(n)] for i in range(n)]
    jacobian = determinant(derivative)
    assert jacobian == div(determinant(matrix), power(denominator, n + 1))
    return point, denominator, jacobian


def points(n):
    def vector(entries):
        return [*entries, *([ZERO] * (n - len(entries)))]

    return [
        [ZERO] * n,
        vector([(Q(1, 3), Q(0))]),
        vector([(Q(0), Q(1, 4))]),
        [(Q(i + 1, 8 * n), Q((-1) ** i, 10 * n)) for i in range(n)],
        [(Q((-1) ** i, 9 * n), Q(i + 1, 11 * n)) for i in range(n)],
    ]


def run():
    rows = []
    for n in (1, 2, 3):
        signature = identity(n + 1)
        signature[n][n] = neg(ONE)
        b, r = boost(n), rotation(n)
        for label, matrix in (("boost", b), ("rotation", r),
                              ("rotation_after_boost", matmul(r, b))):
            det = determinant(matrix)
            assert det == ONE
            assert matmul(matmul(dagger(matrix), signature), matrix) == signature
            sample = points(n)
            images = []
            for z in sample:
                q = pair_base(z, z)
                assert q[1] == 0 and q[0] > 0
                fz, sz, jz = fractional_action(matrix, z)
                assert pair_base(fz, fz)[0] > 0
                images.append((fz, sz, jz))
            for i, z in enumerate(sample):
                fz, sz, jz = images[i]
                for j, w in enumerate(sample):
                    fw, sw, jw = images[j]
                    assert pair_base(fz, fw) == div(pair_base(z, w), mul(sz, conj(sw)))
                    before, after = kernel_shape(z, w), kernel_shape(fz, fw)
                    expected_gain = mul(power(sz, n + 1), conj(power(sw, n + 1)))
                    assert after == mul(expected_gain, before)
                    assert mul(mul(jz, conj(jw)), after) == before
            raw_gains = [div(kernel_shape(fz, fz), kernel_shape(z, z))
                         for z, (fz, _, _) in zip(sample, images)]
            if label == "rotation":
                assert all(gain == ONE for gain in raw_gains)
            else:
                # The coefficient change is not one global cK.
                assert raw_gains[0] != raw_gains[1]
            at_origin = images[0]
            rows.append({
                "complex_dimension": n,
                "kernel_power": n + 1,
                "example": label,
                "matrix": [[encode(value) for value in row] for row in matrix],
                "homogeneous_determinant": encode(det),
                "preserves_signature_form": True,
                "jacobians_checked": len(sample),
                "ordered_kernel_pairs_checked": len(sample) ** 2,
                "image_of_origin": [encode(value) for value in at_origin[0]],
                "affine_jacobian_at_origin": encode(at_origin[2]),
                "raw_diagonal_kernel_ratio_at_origin": encode(raw_gains[0]),
                "raw_diagonal_kernel_ratio_at_first_real_probe": encode(raw_gains[1]),
                "transported_kernel_ratio_at_origin": encode(ONE),
                "full_DRK_verdict": "not tested: matrix covariance only",
            })
    return {
        "arithmetic": "exact rational and Gaussian rational",
        "convention": "J=diag(I_n,-1); last coordinate homogeneous; K=A_n*(1-z.wbar)^(-(n+1))",
        "normalization_scope": "All ratios are independent of the fixed nonzero A_n. No Hilbert measure or freely chosen correction factor is introduced.",
        "scope": "Geometric matrix action, not an intrinsically generated whole-state DRK realization or a dimension-selection theorem.",
        "matrix_count": len(rows),
        "jacobian_count": sum(row["jacobians_checked"] for row in rows),
        "ordered_pair_count": sum(row["ordered_kernel_pairs_checked"] for row in rows),
        "rows": rows,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="Save the verified example snapshot")
    args = parser.parse_args()
    result = run()
    path = ROOT / "papers/no-free-parameters/verification/matrix-examples-results.json"
    if args.write:
        path.write_text(json.dumps(result, indent=2) + "\n")
    else:
        assert json.loads(path.read_text()) == result, "Saved matrix examples differ; inspect before updating"
    print(f"Exact matrix checks passed in complex dimensions 1,2,3: {result['matrix_count']} matrices, "
          f"{result['jacobian_count']} Jacobians, {result['ordered_pair_count']} ordered kernel pairs.")
