#!/usr/bin/env python3
"""
prime_families.py
==================================================================
The CURVED prime families on the CH^2 cosh-shell, drawn correctly:

  * The fixed-offset family  b - a = d  is ONE smooth curve over all real a.
    Its norm is  N(a) = 2a^2 + 2da + d^2  (a parabola in a), minimized at
    a = -d/2, b = d/2 -> VERTEX at (-d/2, d/2), which lies on the ANTI-DIAGONAL
    b = -a (one arm of the X).  So each family touches the X at its vertex and
    sweeps out BOTH arms (a -> +inf gives angle 45 deg, a -> -inf gives 225 deg):
    the curve passes smoothly THROUGH the central region to its reflected arm --
    it is a single continuous arc, not two pieces.

  * The X (the symmetry skeleton): horizontal bisector (b=0, equator), vertical
    bisector (a=0), and the two 45-deg diagonals b=+-a (meridians).  Every family
    is anchored on this X at its vertex.

  * 2 = (1,1) sits on the 45-deg diagonal (the X), NOT on the d=1 family.  Its
    family is d=0 (b=a) whose vertex is the origin, OR equivalently the smallest
    even-offset vertex.  The d=2 family has vertex (-1,1), norm 2, so the d=2
    curve BENDS THROUGH the point of norm 2 on the X.  We draw families so they
    correctly terminate/pass through their vertex on the X (2 is on the X).

PARITY LAW (verified): odd d -> prime-bearing curve; even d -> norm always even
-> composite scaffold (except the single N=2 vertex of d=2 / the d=0 N=2 point).

Examples (odd-offset prime curves):
  d=1: 5,13,41,61,113,181,...   d=3: 17,29,89,149,...   d=5: 37,53,73,97,157,193,...

Output: ../pdf/prime-families.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import atan2, acosh, sqrt, cos, sin
import os

def isprime(n): return n >= 2 and all(n % i for i in range(2, int(n**0.5) + 1))

LIM = 13
DMAX = 2 * LIM
NORM_MAX = 2 * LIM * LIM

def geodesic_r(norm):
    if norm <= 1.0:
        return 0.0
    return 2 * acosh(sqrt(norm))
rmax = geodesic_r(NORM_MAX)

def disk_pt(a, b):
    N = a * a + b * b
    if N < 1:
        return 0.0, 0.0
    rad = geodesic_r(N) / rmax * 0.95
    ang = atan2(b, a)
    return rad * np.cos(ang), rad * np.sin(ang)

def to_disk(a, b):
    return disk_pt(a, b)

def _smooth_polyline(nodes):
    """Place each lattice node at its true disk position and connect them with a
       densified (interpolated) path.  Connecting only ACTUAL lattice nodes means the
       arc turns at the family's real minimum node and NEVER dives below it or crosses
       the center -- it is the honest chord of the line b-a=d, curved only by the cosh
       radial map.  No through-center flip, because we never sample sub-lattice points
       near the vertex."""
    pts = [to_disk(a, b) for (a, b) in nodes]
    if len(pts) < 2:
        return [p[0] for p in pts], [p[1] for p in pts]
    xs0 = np.array([p[0] for p in pts]); ys0 = np.array([p[1] for p in pts])
    # cumulative chord length param for smooth interpolation
    t = np.concatenate([[0], np.cumsum(np.hypot(np.diff(xs0), np.diff(ys0)))])
    if t[-1] == 0:
        return list(xs0), list(ys0)
    tt = np.linspace(0, t[-1], max(200, 8 * len(pts)))
    xs = np.interp(tt, t, xs0); ys = np.interp(tt, t, ys0)
    return list(xs), list(ys)

def offset_curve(d, dense=None):
    """Family b - a = d as a polyline over its ACTUAL lattice nodes, ordered along
       the line.  Turns at its real vertex node; stays on one side; never crosses
       center (only d=0 contains the origin)."""
    nodes = []
    for a in range(-(LIM + abs(d)), LIM + abs(d) + 1):
        b = a + d
        N = a * a + b * b
        if 1 <= N <= NORM_MAX:
            nodes.append((a, b))
    return _smooth_polyline(nodes)

def sum_curve(s, dense=None):
    """Mirror foliation: fixed sum b + a = s, same honest lattice-node polyline."""
    nodes = []
    for a in range(-(LIM + abs(s)), LIM + abs(s) + 1):
        b = s - a
        N = a * a + b * b
        if 1 <= N <= NORM_MAX:
            nodes.append((a, b))
    return _smooth_polyline(nodes)
    return xs, ys

def main():
    fig, ax = plt.subplots(figsize=(13, 13))

    # depth rings + ring labels (geodesic r and the norm it corresponds to)
    for rr in range(1, int(rmax) + 1):
        rad = rr / rmax * 0.95
        ax.add_patch(plt.Circle((0, 0), rad, fill=False, color="0.94", lw=0.6, zorder=0))
    for rr in range(1, int(rmax) + 1):
        rad = rr / rmax * 0.95
        norm_here = np.cosh(rr / 2.0) ** 2
        ax.annotate(f"$r$={rr} (N$\\approx${norm_here:.0f})", (0, rad),
                    fontsize=6, color="0.6", ha="center", va="bottom", zorder=6)

    # ===== fixed-offset family curves =====
    # EVERY family is the SAME kind of curve: one arc through its vertex (a=-d/2).
    # d=0 is NOT special -- it is just the DEGENERATE hyperbola whose arc is the
    # straight diagonal line.  There is no privileged X; no horizontal/vertical/45-deg
    # skeleton.  Only the family arcs themselves.
    for d in range(-DMAX, DMAX + 1):
        xs, ys = offset_curve(d)
        odd = (d % 2 != 0)
        if odd:
            ax.plot(xs, ys, color="crimson", lw=0.8, alpha=0.33, zorder=1)
        else:
            ax.plot(xs, ys, color="0.8", lw=0.5, alpha=0.35, zorder=1)
    # the mirror foliation by fixed sum b+a=s (same treatment, faint)
    for s in range(-DMAX, DMAX + 1):
        xs, ys = sum_curve(s)
        odd = (s % 2 != 0)
        ax.plot(xs, ys, color=("indianred" if odd else "0.86"),
                lw=(0.6 if odd else 0.45), alpha=0.18, zorder=1)

    # ===== the nodes (with norm labels beside each, like the labeled-shell figure) =====
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0: continue
            x, y = to_disk(a, b)
            N = a * a + b * b
            rr = (x * x + y * y) ** 0.5
            ox, oy = (x / rr * 0.026, y / rr * 0.026) if rr > 1e-9 else (0, 0.03)
            if N <= NORM_MAX and isprime(N):
                ax.scatter([x], [y], c="crimson", s=42, zorder=4, edgecolors="k", linewidths=0.4)
                ax.annotate(str(N), (x + ox, y + oy), fontsize=5.5, color="crimson",
                            ha="center", va="center", zorder=7, weight="bold")
            else:
                ax.scatter([x], [y], c="0.62", s=11, zorder=3, alpha=0.5)
                ax.annotate(str(N), (x + ox, y + oy), fontsize=4.0, color="0.55",
                            ha="center", va="center", zorder=6)

    ax.add_patch(plt.Circle((0, 0), 0.95, fill=False, color="black", lw=1.3))
    ax.scatter([0], [0], marker="+", c="0.3", s=90, zorder=5)
    ax.plot([], [], color="crimson", lw=1.0, alpha=0.6, label="odd-offset family $b-a=d$ (prime-bearing arc)")
    ax.plot([], [], color="0.8", lw=1.0, alpha=0.6, label="even-offset family (composite arc; $d{=}0$ is the degenerate straight line)")
    ax.scatter([], [], c="crimson", s=42, edgecolors="k", linewidths=0.4, label="prime norm")
    ax.scatter([], [], c="0.62", s=11, label="composite norm")
    ax.set_xlim(-1.03, 1.03); ax.set_ylim(-1.14, 1.03)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title("Prime families = hyperbola arcs, each turning at its OWN vertex (no privileged X, no center crossing)\n"
                 r"family $b-a=d$: norm $N(a)=2a^2+2da+d^2$; the arc turns at its minimum node (norm $\approx d^2/2$) and stays on one side"
                 "\nonly $d{=}0$ contains the origin; it is the degenerate arc = the straight diagonal line.  odd $d$ prime-bearing, even $d$ composite.",
                 fontsize=9.5)
    ax.legend(loc="lower center", fontsize=7.5, frameon=False, ncol=2, bbox_to_anchor=(0.5, -0.02))

    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "prime-families.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)

if __name__ == "__main__":
    main()
