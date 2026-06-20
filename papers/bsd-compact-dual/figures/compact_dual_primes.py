#!/usr/bin/env python3
"""
compact_dual_primes.py
==================================================================
Primes as nodes of the compact-dual object, placed at their REAL CH2/CP2 angle.

The angle is NOT decorative.  A rational prime enters the Gaussian compact-dual
geometry through its splitting in Z[i] (the CH2/CP2 locus is built on the Gaussian
field), and that splitting DEFINES the angle:

  * SPLIT  p = 1 mod 4 :  p = a^2 + b^2 = (a+bi)(a-bi).  The prime has a genuine
    Gaussian factor a+bi, and its angle is  theta = arg(a+bi) = arctan(b/a).
  * INERT  p = 3 mod 4 :  p stays prime in Z[i]; the node sits on the AXIS (norm
    p^2 along the real direction), angle 0.
  * RAMIFIED p = 2     :  2 = -i (1+i)^2, the node is on the DIAGONAL, angle pi/4.

So the angle is the argument of the prime's Gaussian factor -- forced by the
splitting law, the actual angular coordinate of the CH2/CP2 locus.

Radius is the COSH depth law (same convention as the prime-shell figures):
  Theta = 3 log cosh(r/2) = (3/2) log N  =>  r = 2 arccosh(sqrt N),
with N the node norm:  N = p for split/ramified (p = a^2+b^2),  N = p^2 for inert.

First 100 primes (2..541), primes only.  Colored by splitting type.

Output: ../pdf/compact-dual-primes.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import acosh, atan2, cos, sin, pi, sqrt
import os

def isprime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))

def two_squares(p):
    """smallest a>=1,b>=1 with a^2+b^2=p (exists iff p=1 mod 4 or p=2)."""
    a = 1
    while a * a <= p:
        b2 = p - a * a
        b = int(round(b2 ** 0.5))
        if b >= 1 and a * a + b * b == p:
            return (a, b)
        a += 1
    return None

def prime_node(p, inert_norm="psq"):
    """Return (norm N, angle theta, type) -- the real CH2/CP2 placement of prime p.
       inert_norm: 'psq' uses the lattice-faithful node norm p^2 for inert primes;
                   'p'   uses uniform depth N=p so only the ANGLE distinguishes type."""
    if p == 2:
        return (2, pi / 4, "ramified")          # 2 = -i(1+i)^2, on the diagonal
    if p % 4 == 1:
        a, b = two_squares(p)
        return (p, atan2(b, a), "split")        # p = (a+bi)(a-bi), real angle arg(a+bi)
    # inert: no splitting angle, sits on the axis.  node norm = p^2 (lattice) or p (uniform)
    return (p * p if inert_norm == "psq" else p, 0.0, "inert")

# first 100 primes
PRIMES = []
n = 2
while len(PRIMES) < 100:
    if isprime(n):
        PRIMES.append(n)
    n += 1

# Cosh depth law (same convention as the prime-shell figures):
#   Theta = 3 log cosh(r/2) = (3/2) log N  =>  cosh(r/2) = sqrt(N)  =>  r = 2 arccosh(sqrt N).
# Plot on a LINEAR geodesic-r scale, normalized so the deepest node sits near the rim.
def geodesic_r(N):
    return 2 * acosh(sqrt(N))

TYPE_COLOR = {"split": "crimson", "inert": "darkorange", "ramified": "purple"}

def draw_panel(ax, inert_norm, subtitle):
    nodes = [(p,) + prime_node(p, inert_norm) for p in PRIMES]   # (p, N, theta, type)
    rmax = max(geodesic_r(N) for (_, N, _, _) in nodes)

    def to_disk(N, th):
        rho = geodesic_r(N) / rmax * 0.95
        return rho * cos(th), rho * sin(th), rho

    ax.add_patch(plt.Circle((0, 0), 1.0, fill=False, color="black", lw=1.4, zorder=5))
    for Nref in [2, 5, 13, 41, 113, 313, 541, 541 * 541]:
        rr = geodesic_r(Nref) / rmax * 0.95
        if rr <= 0.96:
            ax.add_patch(plt.Circle((0, 0), rr, fill=False, color="0.93", lw=0.6, zorder=0))

    for (p, N, th, typ) in nodes:
        x, y, rho = to_disk(N, th)
        col = TYPE_COLOR[typ]
        ax.plot([0, x], [0, y], color="0.85", lw=0.4, alpha=0.4, zorder=1)
        ax.scatter([x], [y], c=col, s=26, zorder=4, edgecolors="k", linewidths=0.4)
        if p < 60:
            lx, ly = (rho + 0.045) * cos(th), (rho + 0.045) * sin(th)
            ax.annotate(str(p), (lx, ly), fontsize=6.0, color=col,
                        ha="center", va="center", zorder=6, weight="bold")

    ax.scatter([0], [0], marker="+", c="0.4", s=80, zorder=5)
    ax.set_xlim(-1.13, 1.13); ax.set_ylim(-1.13, 1.13)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(subtitle, fontsize=10)

def main():
    fig, axes = plt.subplots(1, 2, figsize=(20, 10.6))

    draw_panel(axes[0], "p",
               r"A. uniform depth: $N=p$ for all primes"+"\n"
               r"split & inert at comparable depth; the ANGLE alone carries the type")
    draw_panel(axes[1], "psq",
               r"B. lattice-faithful: inert node norm $N=p^2$"+"\n"
               r"inert primes' true $\mathbb{Z}[i]$ node $(p,0)$ has norm $p^2$ $\Rightarrow$ they sit deeper (toward rim)")

    # shared legend
    handles = [
        plt.Line2D([], [], marker='o', ls='', mfc="crimson", mec="k", ms=7,
                   label=r"split $p\equiv1\,\mathrm{mod}\,4$: angle $=\arg(a+bi)$, $p=a^2+b^2$"),
        plt.Line2D([], [], marker='o', ls='', mfc="darkorange", mec="k", ms=7,
                   label=r"inert $p\equiv3\,\mathrm{mod}\,4$: on the axis (angle 0)"),
        plt.Line2D([], [], marker='o', ls='', mfc="purple", mec="k", ms=7,
                   label=r"ramified $p=2$: on the diagonal (angle $\pi/4$)"),
    ]
    fig.legend(handles=handles, loc="lower center", ncol=3, fontsize=9, frameon=False,
               bbox_to_anchor=(0.5, 0.015))
    fig.suptitle("Primes at their real CH$^2$/CP$^2$ angle (first 100 primes, primes only): "
                 r"angle $=$ argument of the prime's Gaussian factor (splitting law $p=(a+bi)(a-bi)$); "
                 r"radius $=2\,\mathrm{arccosh}\sqrt{N}$ (cosh depth)",
                 fontsize=11.5, y=0.99)
    fig.tight_layout(rect=[0, 0.04, 1, 0.95])

    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "compact-dual-primes.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=220, bbox_inches="tight")
    print("wrote", out, "with", len(PRIMES), "primes (", PRIMES[0], "..", PRIMES[-1], ")")

if __name__ == "__main__":
    main()
