"""Verified finite Gram examples, not arithmetic zero-distribution estimates.

Requires python-flint 0.8.0 and NumPy. All Gram entries and final inequalities
use Arb intervals; NumPy supplies only candidate approximate solves/bounds.
The weights are uniform and the *limiting*, unsmoothed cosine weight from
Lamzouri Lemma 3.2. Neither example is an application of its asymptotic lemma.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
from flint import acb, arb, arb_mat, ctx


def sinc(z):
    # Entire implementation also encloses uncertain intervals containing zero.
    return z.sinc_pi()


def kernel(z, weight):
    if weight == "uniform":
        return sinc(z)
    a = arb(2).sqrt() / (2 * arb.pi())
    return (sinc(z + a) + sinc(z - a)) / (
        2 * arb(2).sqrt() * (1 / arb(2).sqrt()).sin())


def real_feature(x):
    return [(acb(arb(str(x))), acb(1))]


def pair_features(x, y):
    z, zbar = acb(arb(str(x)), arb(str(y))), acb(arb(str(x)), -arb(str(y)))
    return ([(z, acb(arb(1) / 2)), (zbar, acb(arb(1) / 2))],
            [(z, acb(0, -arb(1) / 2)), (zbar, acb(0, arb(1) / 2))])


def pairing(f, g, weight):
    """Conjugate-linear in f. C-real symmetry makes the result real."""
    value = sum((a.conjugate() * b * kernel(w - z.conjugate(), weight)
                 for z, a in f for w, b in g), acb(0))
    assert value.imag.contains(0), value
    return value.real


def gram(left, right, weight):
    return arb_mat([[pairing(f, g, weight) for g in right] for f in left])


def positive_ldl(matrix):
    """Verified positive LDL pivots; exact underlying matrix is symmetric."""
    size = matrix.nrows()
    lower = [[arb(0) for _ in range(size)] for _ in range(size)]
    pivots = []
    for i in range(size):
        pivot = matrix[i, i] - sum((lower[i][j] * lower[i][j] * pivots[j]
                                    for j in range(i)), arb(0))
        if not pivot > 0:
            raise ArithmeticError(f"Unverified positive pivot {i}: {pivot}")
        pivots.append(pivot)
        for k in range(i + 1, size):
            lower[k][i] = (matrix[k, i] - sum(
                (lower[k][j] * pivots[j] * lower[i][j] for j in range(i)),
                arb(0))) / pivot
    return pivots


def np_matrix(matrix):
    return np.array([[float(matrix[i, j].mid()) for j in range(matrix.ncols())]
                     for i in range(matrix.nrows())])


def frobenius_sq(matrix):
    # Multiplication works for intervals crossing zero. Arb's general real
    # power operation can return NaN for such an interval, even with exponent 2.
    return sum((matrix[i, j] * matrix[i, j] for i in range(matrix.nrows())
                for j in range(matrix.ncols())), arb(0))


def trace(matrix):
    return sum((matrix[i, i] for i in range(matrix.nrows())), arb(0))


def enclosure(value):
    assert value.is_finite(), value
    return {"ball": value.str(35), "lower": value.lower().str(35),
            "upper": value.upper().str(35)}


def certificate(name, weight, local, outside, targets):
    A, B, D = gram(local, local, weight), gram(local, outside, weight), gram(outside, outside, weight)
    P, Q, H = gram(local, targets, weight), gram(outside, targets, weight), gram(targets, targets, weight)
    positive_ldl(A)
    local_remainder = H - P.transpose() * A.solve(P)
    S = D - B.transpose() * A.solve(B)
    C = Q - B.transpose() * A.solve(P)
    positive_ldl(S)
    full_remainder = local_remainder - C.transpose() * S.solve(C)
    positive_ldl(full_remainder)

    # Pick a candidate lower eigenvalue using NumPy, then prove it by Arb LDL.
    lower_candidate = format(float(np.linalg.eigvalsh(np_matrix(S))[0]) / 2, ".14g")
    kappa = arb(lower_candidate)
    assert kappa > 0
    shifted = arb_mat(S)
    for i in range(S.nrows()):
        shifted[i, i] -= kappa
    positive_ldl(shifted)
    naive_lower = trace(local_remainder) - frobenius_sq(C) / kappa

    # Rounding produces FIXED exact decimal coefficients, not uncertain floats.
    y_np = np.linalg.solve(np_matrix(S), np_matrix(C))
    Y = arb_mat([[arb(format(x, ".12g")) for x in row] for row in y_np])
    R = C - S * Y
    main = C.transpose() * Y + Y.transpose() * C - Y.transpose() * S * Y
    corrected_lower = trace(local_remainder - main) - frobenius_sq(R) / kappa
    assert corrected_lower > 0, (name, corrected_lower)

    # Independent direct full-Gram solve checks the block elimination identity.
    all_features = local + outside
    G = gram(all_features, all_features, weight)
    b = gram(all_features, targets, weight)
    direct = H - b.transpose() * G.solve(b)
    for i in range(len(targets)):
        for j in range(len(targets)):
            assert (direct[i, j] - full_remainder[i, j]).contains(0)
    identity_residual = (C.transpose() * S.solve(C) - main -
                         R.transpose() * S.solve(R))
    for i in range(len(targets)):
        for j in range(len(targets)):
            assert identity_residual[i, j].contains(0)

    # In these configurations, the first k local features are g-pair features;
    # every other comparison feature is simple-real, and targets are the h's.
    k = len(targets)
    n = len(all_features) - k
    signs = [2] * k + [1] * n + [-2] * k
    total_gram = gram(all_features + targets, all_features + targets, weight)
    energy = sum((signs[i] * signs[j] * total_gram[i, j] * total_gram[i, j]
                  for i in range(len(signs)) for j in range(len(signs))), arb(0))
    mass = sum((signs[i] * total_gram[i, i] for i in range(len(signs))), arb(0))
    assert (mass - (n + 2 * k)).contains(0)
    slack = energy - 2 * mass + n
    assert slack - 8 * trace(full_remainder) > 0

    return {"name": name, "weight": weight, "local_size": len(local),
            "outside_size": len(outside), "target_size": len(targets),
            "local_trace": enclosure(trace(local_remainder)),
            "full_trace": enclosure(trace(full_remainder)),
            "certified_S_lower_bound": lower_candidate,
            "naive_lower": enclosure(naive_lower),
            "approximate_solve_residual_sq": enclosure(frobenius_sq(R)),
            "verified_remainder_lower": enclosure(corrected_lower),
            "counting_gain_lower_coefficient_8": enclosure(8 * corrected_lower),
            "full_counting_slack": enclosure(slack),
            "factor_8_gain_verified_against_full_slack": True,
            "interval_LDL_positive": True,
            "direct_block_identity_checked": True,
            "approximate_solve_identity_checked": True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bits", type=int, default=256)
    parser.add_argument("--json", type=Path, default=Path(__file__).with_name("gram-certificates.json"))
    args = parser.parse_args()
    ctx.prec = args.bits
    rows = []
    g, h = pair_features(0, "1/4")
    for weight in ("uniform", "limiting_cosine"):
        for n in (2, 4, 8, 16, 32):
            row = certificate(f"lattice_N{n}", weight, [g],
                              [real_feature(j) for j in range(-n, n + 1)], [h])
            if weight == "uniform":
                b = arb(1) / 4
                cb = 2 * (arb.pi() * b).sinh()**2 / arb.pi()**2
                exact = (2 * arb.pi() * b).sinh() / (4 * arb.pi() * b) - arb(1) / 2
                exact -= cb * sum((arb(j)**2 / (arb(j)**2 + b*b)**2 for j in range(1, n + 1)), arb(0))
                low = cb / ((n + 1) * (1 + b*b / (n + 1)**2)**2)
                high = cb / n
                assert exact - low > 0 and high - exact > 0
                row["lattice_exact_leakage"] = enclosure(exact)
                row["analytic_tail_lower"] = enclosure(low)
                row["analytic_tail_upper"] = enclosure(high)
            rows.append(row)
            print(weight, n, row["full_trace"]["ball"], flush=True)

    g1, h1 = pair_features("-2/5", "1/5")
    g2, h2 = pair_features("21/10", "3/10")
    for weight in ("uniform", "limiting_cosine"):
        rows.append(certificate("irregular_two_pairs", weight,
            [g1, g2, real_feature("1/2"), real_feature("19/10")],
            [real_feature(x) for x in ("-26/5", "-4", "-13/5", "-13/10", "33/10", "24/5")],
            [h1, h2]))

    result = {"status": "interval-certified finite synthetic configurations; no zeta zeros used",
              "bits": args.bits, "python_flint_version": __import__("flint").__version__,
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "kernel_scope": "exact uniform and unsmoothed limiting cosine weights, not an asymptotic arithmetic application",
              "certificate_method": "analytic kernel + interval LDL of S-kappa I + fixed decimal approximate solve with residual enclosure",
              "examples": rows}
    args.json.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Certified {len(rows)} configurations at {args.bits} bits: {args.json}")


if __name__ == "__main__":
    main()
