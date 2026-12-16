#!/usr/bin/env python3
"""
3+2 meet-in-the-middle 5-decomposition solver vs. Riemann-Roch kernel approach.

Given Q = kG and a factor base F = {P_i = [a_i]G}, find a 5-tuple
    Q = s1*P_i1 + ... + s5*P_i5,  s_j in {+1,-1}
so that k = sum(s_j * a_ij) mod n.

MITM:
  - pair table: all unordered pairs (i<=j) with both signs, keyed by point.
  - triple loop: for each triple (i<=j<=k) and signs, look up Q - triple in table.
  - Complexity O(|F|^3) group ops, O(|F|^2) memory.

Kernel approach:
  - For each candidate 5-tuple, build the 6x6 Riemann-Roch kernel with R = -sum(P_i),
    recover (c0..c5), then verify the relation.
  - This is the algebraic approach; the benchmark uses the same factor base and
    the same target so the two methods are comparable.
"""

import argparse
import secrets
import time
from collections import defaultdict

from frontier2_part2_audit import (
    P,
    G,
    N_ORD,
    ec_add,
    ec_mul,
    ec_neg,
    riemann_roch_kernel,
)


def make_factor_base(r):
    """Factor base of 2^r known multiples of G: P_i = [a_i]G with a_i = i+1."""
    size = 1 << r
    scalars = list(range(1, size + 1))
    points = [ec_mul(a, G) for a in scalars]
    return scalars, points


def point_key(pt):
    return "O" if pt is None else (pt[0], pt[1])


def build_pair_table(points):
    """Map point -> list of (i, j, si, sj) with i<=j, signs in {+1,-1}."""
    table = defaultdict(list)
    n = len(points)
    for i in range(n):
        pi = points[i]
        # i == j: only need +P_i + P_j and +P_i - P_j; -P_i-P_j is the negative
        # of the former, but we keep all sign combos for simplicity and dedupe later.
        for j in range(i, n):
            pj = points[j]
            for si in (1, -1):
                spi = pi if si == 1 else ec_neg(pi)
                for sj in (1, -1):
                    spj = pj if sj == 1 else ec_neg(pj)
                    table[point_key(ec_add(spi, spj))].append((i, j, si, sj))
    return table


def mitm_solve(points, scalars, target, max_solutions=1):
    """Find 5-decompositions target = s1*P_i1 + ... + s5*P_i5."""
    table = build_pair_table(points)
    n = len(points)
    solutions = []
    seen = set()
    for i in range(n):
        pi = points[i]
        for j in range(i, n):
            pj = points[j]
            for k in range(j, n):
                pk = points[k]
                for si in (1, -1):
                    spi = pi if si == 1 else ec_neg(pi)
                    for sj in (1, -1):
                        spj = pj if sj == 1 else ec_neg(pj)
                        for sk in (1, -1):
                            spk = pk if sk == 1 else ec_neg(pk)
                            triple = ec_add(ec_add(spi, spj), spk)
                            need = ec_add(target, ec_neg(triple))
                            for (a, b, sa, sb) in table.get(point_key(need), ()):
                                inds = (i, j, k, a, b)
                                signs = (si, sj, sk, sa, sb)
                                key = (inds, signs)
                                if key in seen:
                                    continue
                                seen.add(key)
                                kval = 0
                                for idx, sg in zip(inds, signs):
                                    kval = (kval + sg * scalars[idx]) % N_ORD
                                solutions.append((inds, signs, kval))
                                if len(solutions) >= max_solutions:
                                    return solutions
    return solutions


def kernel_verify_tuple(points, inds, signs, target):
    """Verify target = sum(s_i P_i) via the 6-point Riemann-Roch relation.

    The six points [target, -s_1 P_i1, ..., -s_5 P_i5] sum to O exactly when
    target = sum(s_i P_i).  In that case they lie on a Weierstrass cubic
    c0 + c1 x + c2 y + c3 x^2 + c4 x y + c5 x^3 = 0, i.e. the 6x6 kernel
    is nontrivial.  This is the algebraic certificate used by the kernel method.
    """
    pts6 = [target] + [ec_neg(points[idx]) if sg == 1 else points[idx] for idx, sg in zip(inds, signs)]
    ker = riemann_roch_kernel(pts6)
    if ker is None:
        return False
    c0, c1, c2, c3, c4, c5 = ker
    for x, y in pts6:
        if (c0 + c1 * x + c2 * y + c3 * x * x + c4 * x * y + c5 * x * x * x) % P != 0:
            return False
    return True


def kernel_solve(points, scalars, target, max_solutions=1):
    """Naive kernel-based 5-decomposition: enumerate 5-tuples, test kernel relation."""
    n = len(points)
    solutions = []
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                for l in range(k, n):
                    for m in range(l, n):
                        inds = (i, j, k, l, m)
                        # signs: fix first sign + to avoid global negation duplicates
                        for s2 in (1, -1):
                            for s3 in (1, -1):
                                for s4 in (1, -1):
                                    for s5 in (1, -1):
                                        signs = (1, s2, s3, s4, s5)
                                        if kernel_verify_tuple(points, inds, signs, target):
                                            kval = 0
                                            for idx, sg in zip(inds, signs):
                                                kval = (kval + sg * scalars[idx]) % N_ORD
                                            solutions.append((inds, signs, kval))
                                            if len(solutions) >= max_solutions:
                                                return solutions
    return solutions


def verify_solution(points, scalars, target, sol):
    inds, signs, kval = sol
    total = None
    for idx, sg in zip(inds, signs):
        pt = points[idx]
        total = ec_add(total, pt if sg == 1 else ec_neg(pt))
    if total != target:
        return False
    kcheck = 0
    for idx, sg in zip(inds, signs):
        kcheck = (kcheck + sg * scalars[idx]) % N_ORD
    return kcheck == kval


def bench(r, target_k, max_solutions=1):
    scalars, points = make_factor_base(r)
    target = ec_mul(target_k, G)

    t0 = time.perf_counter()
    mitm = mitm_solve(points, scalars, target, max_solutions=max_solutions)
    t1 = time.perf_counter()
    mitm_ok = all(verify_solution(points, scalars, target, s) for s in mitm)

    # Kernel enumeration is O(n^5 * 16); cap r to keep runtime sane.
    if r <= 5:
        t2 = time.perf_counter()
        ker = kernel_solve(points, scalars, target, max_solutions=max_solutions)
        t3 = time.perf_counter()
        ker_ok = all(verify_solution(points, scalars, target, s) for s in ker)
        ker_time = t3 - t2
        ker_count = len(ker)
    else:
        ker_time = None
        ker_count = None
        ker_ok = None

    return {
        "r": r,
        "size": len(points),
        "mitm_time": t1 - t0,
        "mitm_count": len(mitm),
        "mitm_ok": mitm_ok,
        "kernel_time": ker_time,
        "kernel_count": ker_count,
        "kernel_ok": ker_ok,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--r-min", type=int, default=1)
    ap.add_argument("--r-max", type=int, default=10)
    ap.add_argument("--target-k", type=lambda s: int(s, 0), default=None)
    ap.add_argument("--max-solutions", type=int, default=1)
    args = ap.parse_args()

    target_k = args.target_k
    if target_k is None:
        # Default target is a known 5-decomposition of the factor base:
        # k = 1 + 2 + 3 + 4 + 5 = 15, so Q = 15G = P0+P1+P2+P3+P4.
        target_k = 15
    print(f"target k = {target_k}")
    print(
        f"{'r':>2} | {'|F|':>5} | {'MITM time':>10} | {'sols':>4} | {'ok':>4} | "
        f"{'kernel time':>12} | {'sols':>4} | {'ok':>4}"
    )
    print("-" * 78)
    for r in range(args.r_min, args.r_max + 1):
        res = bench(r, target_k, max_solutions=args.max_solutions)
        kt = "n/a" if res["kernel_time"] is None else f"{res['kernel_time']:.4f}s"
        kc = "n/a" if res["kernel_count"] is None else str(res["kernel_count"])
        ko = "n/a" if res["kernel_ok"] is None else str(res["kernel_ok"])
        print(
            f"{res['r']:2d} | {res['size']:5d} | {res['mitm_time']:9.4f}s | "
            f"{res['mitm_count']:4d} | {str(res['mitm_ok']):>4} | "
            f"{kt:>12} | {kc:>4} | {ko:>4}"
        )


if __name__ == "__main__":
    main()