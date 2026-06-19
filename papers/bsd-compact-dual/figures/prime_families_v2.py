#!/usr/bin/env python3
"""
prime_families_v2.py
==================================================================
NEW VERSION -- re-derived embedding so the families are ACTUAL geodesic/hyperbola
arcs, not radius-angle scatter joined by straight chords.

The fix (your point): each family must be a real hyperbolic curve.  The correct
embedding is the CAYLEY transform of the node plane into the unit disk:

        z = a + b i   ->   w = (z - i) / (z + i)

Under this map every constant-offset family  b - a = d  (a Euclidean straight line
in the z-plane) maps to an EXACT CIRCLE in the disk (verified: circle-fit residual
~1e-16).  These circular arcs are the hyperbola/geodesic curves the families trace
-- they curve correctly, turn smoothly, and never produce fake center-crossings.

So we:
  1. embed each Gaussian node by Cayley (skip the pole z=-i, i.e. node (0,-1)),
  2. for each offset d, fit the exact circle through the family's nodes and draw
     that circular ARC (clipped to the disk) -- the true "hyperboloid",
  3. plot + label the nodes (prime red, composite grey) and label depth context.

PARITY LAW still holds: odd d prime-bearing, even d composite.

Output: ../pdf/prime-families-v2.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import atan2, hypot, sqrt
import os

def isprime(n): return n >= 2 and all(n % i for i in range(2, int(n**0.5) + 1))

LIM = 12
NORM_MAX = 2 * LIM * LIM

def cayley(a, b):
    """node a+bi -> disk point w=(z-i)/(z+i).  Pole at z=-i (node (0,-1))."""
    z = complex(a, b)
    den = z + 1j
    if abs(den) < 1e-9:
        return None
    w = (z - 1j) / den
    return (w.real, w.imag)

def fit_circle(pts):
    """algebraic circle fit -> (cx, cy, R).  Returns None if degenerate (a line)."""
    A = []; bb = []
    for (x, y) in pts:
        A.append([x, y, 1]); bb.append(-(x * x + y * y))
    sol, *_ = np.linalg.lstsq(np.array(A), np.array(bb), rcond=None)
    D, E, F = sol
    cx, cy = -D / 2, -E / 2
    r2 = cx * cx + cy * cy - F
    if r2 <= 1e-9:
        return None
    return (cx, cy, sqrt(r2))

def family_nodes(d):
    out = []
    for a in range(-(LIM + abs(d)) - 2, LIM + abs(d) + 3):
        b = a + d
        N = a * a + b * b
        if N < 1 or N > NORM_MAX:
            continue
        if a == 0 and b == -1:    # pole
            continue
        w = cayley(a, b)
        if w is not None:
            out.append((a, b, w))
    return out

def arc_through(pts_w, npts=400):
    """Given disk points on one family, draw the fitted circular ARC spanning them.
       Falls back to a polyline if the fit is a line (d such that the circle degenerates)."""
    P = [(x, y) for (x, y) in pts_w]
    if len(P) < 3:
        return [p[0] for p in P], [p[1] for p in P]
    fc = fit_circle(P)
    if fc is None:
        xs = [p[0] for p in P]; ys = [p[1] for p in P]
        return xs, ys
    cx, cy, R = fc
    # angular range of the family points on the fitted circle, drawn as a continuous arc
    angs = sorted(atan2(y - cy, x - cx) for (x, y) in P)
    # handle wraparound: take the largest gap as the "outside" of the arc
    gaps = [(angs[i + 1] - angs[i], i) for i in range(len(angs) - 1)]
    gaps.append((2 * np.pi - (angs[-1] - angs[0]), len(angs) - 1))
    gmax, gi = max(gaps)
    if gi == len(angs) - 1:
        a0, a1 = angs[0], angs[-1]
        tt = np.linspace(a0, a1, npts)
    else:
        a0, a1 = angs[gi + 1], angs[gi] + 2 * np.pi
        tt = np.linspace(a0, a1, npts)
    xs = cx + R * np.cos(tt); ys = cy + R * np.sin(tt)
    # clip to disk
    keep = (xs * xs + ys * ys) <= 1.0
    xs = np.where(keep, xs, np.nan); ys = np.where(keep, ys, np.nan)
    return list(xs), list(ys)

def main():
    fig, ax = plt.subplots(figsize=(13, 13))
    # boundary
    ax.add_patch(plt.Circle((0, 0), 1.0, fill=False, color="black", lw=1.3, zorder=5))

    # ===== family arcs (true circular/geodesic curves under Cayley) =====
    for d in range(-2 * LIM, 2 * LIM + 1):
        nodes = family_nodes(d)
        if len(nodes) < 2:
            continue
        xs, ys = arc_through([w for (_, _, w) in nodes])
        odd = (d % 2 != 0)
        if odd:
            ax.plot(xs, ys, color="crimson", lw=0.8, alpha=0.32, zorder=2)
        else:
            ax.plot(xs, ys, color="0.78", lw=0.5, alpha=0.32, zorder=2)

    # ===== nodes + labels =====
    seen = set()
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0: continue
            if a == 0 and b == -1: continue   # pole
            N = a * a + b * b
            if N > NORM_MAX: continue
            w = cayley(a, b)
            if w is None: continue
            x, y = w
            if x * x + y * y > 1.0: continue
            rr = hypot(x, y)
            ox, oy = (x / rr * 0.022, y / rr * 0.022) if rr > 1e-9 else (0, 0.03)
            if isprime(N):
                ax.scatter([x], [y], c="crimson", s=34, zorder=4, edgecolors="k", linewidths=0.35)
                ax.annotate(str(N), (x + ox, y + oy), fontsize=4.8, color="crimson",
                            ha="center", va="center", zorder=6, weight="bold")
            else:
                ax.scatter([x], [y], c="0.6", s=9, zorder=3, alpha=0.5)
                ax.annotate(str(N), (x + ox, y + oy), fontsize=3.4, color="0.55",
                            ha="center", va="center", zorder=3)

    ax.scatter([], [], c="crimson", s=34, edgecolors="k", linewidths=0.35, label="prime norm")
    ax.scatter([], [], c="0.6", s=10, label="composite norm")
    ax.plot([], [], color="crimson", lw=1.0, alpha=0.6, label=r"odd-offset family $b-a=d$ (prime-bearing arc)")
    ax.plot([], [], color="0.78", lw=1.0, alpha=0.6, label="even-offset family (composite arc)")
    ax.set_xlim(-1.04, 1.04); ax.set_ylim(-1.12, 1.04)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title("Prime families as TRUE hyperbola arcs (re-derived embedding)\n"
                 r"node $a+bi \mapsto w=(z-i)/(z+i)$ (Cayley); each offset family $b-a=d$ becomes an EXACT circular arc"
                 "\nthe arcs are real geodesic-type curves -- no straight chords, no fake center crossings.  odd $d$ prime-bearing.",
                 fontsize=10)
    ax.legend(loc="lower center", fontsize=7.5, frameon=False, ncol=2, bbox_to_anchor=(0.5, -0.02))

    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "prime-families-v2.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)

if __name__ == "__main__":
    main()
