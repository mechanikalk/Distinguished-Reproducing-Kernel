# Baez-Duarte distance d_N^2 = min_c || 1 - sum_{k<=N} c_k rho_{1/k} ||^2 in L^2(0,1),
# rho_{1/k}(x) = {1/(kx)} - (1/k){1/x}.  Substituting x = 1/t gives rho_{1/k}(1/t) = {floor(t)/k},
# a step function, so Gram entries are G_jk = sum_n {n/j}{n/k}/(n(n+1)), b_k = sum_n {n/k}/(n(n+1)).
import numpy as np, math, sys
from numpy.linalg import solve, lstsq
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
M = int(sys.argv[2]) if len(sys.argv) > 2 else 2_000_000
ks = np.arange(2, N + 1)
G = np.zeros((len(ks), len(ks))); b = np.zeros(len(ks))
B = 100_000
for start in range(1, M + 1, B):
    n = np.arange(start, min(start + B, M + 1), dtype=np.float64)
    w = 1.0 / (n * (n + 1.0))
    V = np.mod(n[:, None], ks[None, :]) / ks[None, :]        # {n/k}
    G += (V * w[:, None]).T @ V
    b += (V * w[:, None]).sum(axis=0)
# tail beyond M: {n/j}{n/k} averages ~1/4 (1/3 on diagonal), {n/k} ~ 1/2
tailw = 1.0 / (M + 1)
G += 0.25 * tailw; G[np.diag_indices_from(G)] += (1/3 - 1/4) * tailw; b += 0.5 * tailw
def moebius(n):
    r, p = 1, 2
    m = n
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0: return 0
            r = -r
        p += 1
    if m > 1: r = -r
    return r
print(f"N={N}, M={M}")
print(" N    d_N^2(optimal)  d_N^2*logN   BD-weights ||1-f||^2  BD*logN")
for n_ in [10, 20, 50, 100, 150, 200, 300, 400, 600, 800, 1000]:
    if n_ > N: break
    idx = ks <= n_
    Gn, bn = G[np.ix_(idx, idx)], b[idx]
    # optimal: d^2 = 1 - b^T G^{-1} b  (regularised solve)
    c, *_ = lstsq(Gn, bn, rcond=1e-12)
    d2 = 1 - bn @ c
    # Baez-Duarte weights c_k = mu(k)(1 - log k/log n)
    kk = ks[idx]
    cbd = np.array([-moebius(int(k)) * (1 - math.log(k) / math.log(n_)) for k in kk])
    dbd = 1 - 2 * cbd @ bn + cbd @ Gn @ cbd
    print(f"{n_:4d}  {d2:12.6f}  {d2*math.log(n_):10.5f}    {dbd:12.6f}  {dbd*math.log(n_):10.5f}")
print("Burnol/BBLS constant 2+gamma-log(4pi) =", 2 + 0.5772156649 - math.log(4 * math.pi))
