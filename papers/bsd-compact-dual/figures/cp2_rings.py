#!/usr/bin/env python3
"""
cp2_rings.py
==================================================================
CP^2 as LABELED RINGS (the compact-dual picture done right).

Under the dual rho -> i rho the OPEN shells of CH^2 become CLOSED orbits -- RINGS.
A Gaussian prime is therefore not a point but the whole ring at its norm-radius:
its unit-associates (g, ig, -g, -ig) are 4 points ON ONE RING, so "which of the 4"
never arises -- the prime IS the ring (the ideal/orbit).

Ring multiplicity is pure arithmetic (verified):
  * SPLIT  p = 1 mod 4 :  p = g*conj(g) splits into TWO Gaussian primes, each with
                          4 unit associates  -> 8 nodes on the ring.
  * INERT  p = 3 mod 4 :  p stays prime in Z[i], at norm p^2, 4 associates
                          -> 4 nodes on the ring (on the axes).
  * RAMIFIED p = 2     :  (1+i), 4 associates -> 4 nodes (on the diagonals).
The 8-vs-4 split IS the p=1 vs p=3 mod 4 law -- the CP^2 rings display it.

Radial law (compact dual): same cosh-derived ruler as CH^2 so it overlays --
  radius = 2 arccosh(sqrt N) / R, ring drawn as the full circle at that radius.
Every ring is labeled (N, p, type); every prime node is labeled (a+bi).

Output: ../pdf/cp2-rings.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import atan2, acosh, sqrt
from collections import defaultdict
import os

def gauss_prime(a, b):
    n = a * a + b * b
    if a == 0 or b == 0:
        m = abs(a + b)
        return m > 1 and m % 4 == 3 and all(m % d for d in range(2, int(m**0.5) + 1))
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))

def isprime(n): return n >= 2 and all(n % i for i in range(2, int(n**0.5) + 1))

LIM = 12
NORM_MAX = 2 * LIM * LIM

def geodesic_r(N): return 2 * acosh(sqrt(N))
RMAX = geodesic_r(NORM_MAX)

def radius_of(N):
    return geodesic_r(N) / RMAX * 0.95

def disk_xy(a, b):
    N = a * a + b * b
    rad = radius_of(N)
    ang = atan2(b, a)
    return rad * np.cos(ang), rad * np.sin(ang)

def ring_type(N):
    if N == 2: return ("ramified", 2)
    if isprime(N): return ("split", N)           # p = N, p=1 mod4
    r = int(round(N**0.5))
    if r * r == N and isprime(r) and r % 4 == 3:  # inert: norm p^2
        return ("inert", r)
    return (None, None)

def gauss_label(a, b):
    if b == 0: return f"{a}"
    if a == 0: return ("i" if b == 1 else "-i" if b == -1 else f"{b}i")
    bi = ("i" if abs(b) == 1 else f"{abs(b)}i")
    return f"{a}{'+' if b>0 else '-'}{bi}"

def main():
    fig, ax = plt.subplots(figsize=(13, 13))

    # collect prime rings: norm -> list of prime nodes
    rings = defaultdict(set)
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0: continue
            if gauss_prime(a, b) and a * a + b * b <= NORM_MAX:
                rings[a * a + b * b].add((a, b))

    color = {"split": "crimson", "inert": "darkorange", "ramified": "purple"}

    # faint composite nodes for context (the scaffold the rings sit in)
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0: continue
            N = a * a + b * b
            if N <= NORM_MAX and not gauss_prime(a, b):
                x, y = disk_xy(a, b)
                ax.scatter([x], [y], c="0.82", s=6, zorder=2, alpha=0.5)
                ax.annotate(str(N), (x, y), fontsize=3.2, color="0.7",
                            ha="center", va="center", zorder=2)

    # draw each prime RING + its nodes + labels
    for N in sorted(rings):
        typ, p = ring_type(N)
        c = color.get(typ, "crimson")
        rad = radius_of(N)
        # the ring (closed compact orbit)
        ax.add_patch(plt.Circle((0, 0), rad, fill=False, color=c, lw=1.0, alpha=0.55, zorder=3))
        # the prime nodes on it, labeled by a+bi
        for (a, b) in sorted(rings[N]):
            x, y = disk_xy(a, b)
            ax.scatter([x], [y], c=c, s=34, zorder=5, edgecolors="k", linewidths=0.35)
            rr = (x * x + y * y) ** 0.5
            ox, oy = (x / rr * 0.03, y / rr * 0.03) if rr > 1e-9 else (0, 0.03)
            ax.annotate(gauss_label(a, b), (x + ox, y + oy), fontsize=4.6, color=c,
                        ha="center", va="center", zorder=6, weight="bold")
        # ring label (N, p, type, node count) placed on the +y axis crossing
        cnt = len(rings[N])
        lbl = f"N={N} (p={p}, {typ}, {cnt})"
        ax.annotate(lbl, (0, rad), fontsize=5.0, color=c, ha="center", va="bottom",
                    zorder=7, alpha=0.9)

    ax.add_patch(plt.Circle((0, 0), 0.95, fill=False, color="black", lw=1.3))
    ax.scatter([0], [0], marker="+", c="0.3", s=90, zorder=8)
    # legend
    ax.add_patch(plt.Circle((0, 0), -1, fill=False))  # no-op keep
    ax.plot([], [], color="crimson", lw=1.2, label=r"SPLIT ring ($p\equiv1\,\mathrm{mod}\,4$): 8 nodes (2 primes $\times$ 4 units)")
    ax.plot([], [], color="darkorange", lw=1.2, label=r"INERT ring ($p\equiv3\,\mathrm{mod}\,4$, norm $p^2$): 4 nodes (on axes)")
    ax.plot([], [], color="purple", lw=1.2, label=r"RAMIFIED ring ($p=2$, $1+i$): 4 nodes (on diagonals)")
    ax.scatter([], [], c="0.82", s=8, label="composite scaffold node (labeled by norm)")
    ax.set_xlim(-1.04, 1.04); ax.set_ylim(-1.12, 1.04)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title("CP$^2$ as labeled RINGS: a prime is the whole compact orbit (ring), not a point\n"
                 r"radius $=2\,\mathrm{arccosh}\sqrt{N}$ (same ruler as CH$^2$); the 4 unit-associates are 4 points on ONE ring"
                 "\nring multiplicity = the $p \\,\\mathrm{mod}\\, 4$ law:  SPLIT $\\to$ 8 nodes,  INERT/RAMIFIED $\\to$ 4 nodes",
                 fontsize=10)
    ax.legend(loc="lower center", fontsize=7, frameon=False, ncol=1, bbox_to_anchor=(0.5, -0.02))

    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "cp2-rings.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)
    print("rings:", {N: len(rings[N]) for N in sorted(rings)})

if __name__ == "__main__":
    main()
