import numpy as np, math, sys
from numpy.linalg import lstsq
N = int(sys.argv[1]); M = int(sys.argv[2])
ks = np.arange(2, N + 1)
G = np.zeros((len(ks), len(ks))); b = np.zeros(len(ks)); B = 100_000
for start in range(1, M + 1, B):
    n = np.arange(start, min(start + B, M + 1), dtype=np.float64); w = 1.0 / (n * (n + 1.0))
    V = np.mod(n[:, None], ks[None, :]) / ks[None, :]
    G += (V * w[:, None]).T @ V; b += (V * w[:, None]).sum(axis=0)
tw = 1.0 / (M + 1); G += 0.25 * tw; G[np.diag_indices_from(G)] += (1/3 - 1/4) * tw; b += 0.5 * tw
def moebius(n):
    r, p, m = 1, 2, n
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0: return 0
            r = -r
        p += 1
    if m > 1: r = -r
    return r
mu = np.array([moebius(int(k)) for k in ks], dtype=float)
print("  N   optimal*logN |  ||1-f_N||^2 * log N for smoothing order k = 1,2,3,4,6")
for n_ in [50, 100, 200, 400, 700, 1000]:
    if n_ > N: break
    idx = ks <= n_; Gn, bn, kk = G[np.ix_(idx, idx)], b[idx], ks[idx]
    c, *_ = lstsq(Gn, bn, rcond=1e-12); d2 = 1 - bn @ c
    row = f"{n_:4d}  {d2*math.log(n_):10.5f}   |"
    for kpow in [1, 2, 3, 4, 6]:
        cw = -mu[idx] * (1 - np.log(kk) / math.log(n_)) ** kpow
        dk = 1 - 2 * cw @ bn + cw @ Gn @ cw
        row += f" {dk*math.log(n_):9.4f}"
    print(row)
