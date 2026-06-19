#!/usr/bin/env python3
"""
cp2_overlay.py
==================================================================
A CP^2 representation on a plotting axis COMPATIBLE with the CH^2 primes-on-shell
image, so the two can be overlaid.

Compatibility requirement: a node n = a+bi must sit at the SAME ANGLE on both
faces (so the same node is on the same ray), with the RADIUS being each face's
own reading.  Then overlaying puts a node's CH^2 point and CP^2 point on one ray,
and the prime/composite sieve is read as the relation between the two radii.

Shared axis:
  angle  = arg(a+bi)                              (identical on both faces)
  CH^2 radius : geodesic r_- from the cosh law,   cosh(r_-/2) = sqrt(N),
                r_- = 2 arccosh(sqrt N),  plotted r_-/R * 0.95   (the open shell)
  CP^2 radius : the compact dual reading.  Under rho -> i rho the radial law
                cosh -> cos: the compact geodesic r_+ satisfies cos(r_+/2) = 1/sqrt(N)
                (the dual of cosh(r_-/2)=sqrt N after the standard reciprocation),
                so r_+ = 2 arccos(1/sqrt N) in [0, pi).  We plot r_+/pi * 0.95.
                This is BOUNDED (the compact face closes) and uses the SAME angle,
                so it overlays directly on the CH^2 disk.

Three outputs in one figure: CH^2 face, CP^2 face (compatible axis), and the OVERLAY.

Output: ../pdf/cp2-overlay.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import atan2, acosh, acos, sqrt, cos, sin, pi
import os

def gauss_prime(a, b):
    n = a * a + b * b
    if a == 0 or b == 0:
        m = abs(a + b)
        return m > 1 and m % 4 == 3 and all(m % d for d in range(2, int(m**0.5) + 1))
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))

LIM = 14

# --- CH^2 radial: geodesic r from the cosh law ---
def r_ch(N):
    return 2 * acosh(sqrt(N))
RCH = r_ch(2 * LIM * LIM)

# --- CP^2 radial: compact geodesic, cosh->cos under rho->i rho ---
def r_cp(N):
    return 2 * acos(1.0 / sqrt(N))   # in [0, pi); bounded -> the compact face closes
RCP = pi  # max of r_cp as N->inf

def ch_xy(a, b):
    N = a * a + b * b
    rad = r_ch(N) / RCH * 0.95
    ang = atan2(b, a)
    return rad * cos(ang), rad * sin(ang)

def cp_xy(a, b):
    N = a * a + b * b
    rad = r_cp(N) / RCP * 0.95         # SAME 0.95 disk scale, SAME angle -> compatible axis
    ang = atan2(b, a)
    return rad * cos(ang), rad * sin(ang)

def draw_face(ax, coord, title, prime_color, comp_color, ring_fn=None):
    ax.add_patch(plt.Circle((0, 0), 0.95, fill=False, color="black", lw=1.2))
    if ring_fn:
        ring_fn(ax)
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0:
                continue
            x, y = coord(a, b)
            if gauss_prime(a, b):
                ax.scatter([x], [y], c=prime_color, s=22, zorder=4, edgecolors="k", linewidths=0.2)
            else:
                ax.scatter([x], [y], c=comp_color, s=8, zorder=2, alpha=0.5)
    ax.scatter([0], [0], marker="+", c="0.4", s=70, zorder=5)
    ax.set_aspect("equal"); ax.axis("off"); ax.set_xlim(-1.02, 1.02); ax.set_ylim(-1.02, 1.02)
    ax.set_title(title, fontsize=10)

def main():
    fig, axes = plt.subplots(1, 3, figsize=(20, 7.2))

    draw_face(axes[0], ch_xy,
              r"$\mathbb{CH}^2$ face (open): radius $=2\,\mathrm{arccosh}\sqrt{N}$"+"\n(the cosh shell, primes-on-shell layout)",
              "crimson", "0.55")
    draw_face(axes[1], cp_xy,
              r"$\mathbb{CP}^2$ face (compact): radius $=2\,\arccos(1/\sqrt{N})$"+"\n(cosh$\\to$cos under $\\rho\\to i\\rho$; bounded, closes)",
              "indianred", "0.55")

    # --- overlay on the SAME axis ---
    ax = axes[2]
    ax.add_patch(plt.Circle((0, 0), 0.95, fill=False, color="black", lw=1.2))
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0:
                continue
            xh, yh = ch_xy(a, b); xc, yc = cp_xy(a, b)
            prime = gauss_prime(a, b)
            # connector along the shared ray: the two readings of one node
            ax.plot([xh, xc], [yh, yc], color=("crimson" if prime else "0.8"),
                    lw=0.5, alpha=0.6, zorder=1)
            if prime:
                ax.scatter([xh], [yh], c="teal", s=16, zorder=3)        # CH2 reading
                ax.scatter([xc], [yc], c="crimson", s=16, zorder=3)     # CP2 reading
            else:
                ax.scatter([xh], [yh], c="0.55", s=5, alpha=0.5, zorder=2)
                ax.scatter([xc], [yc], c="0.7", s=5, alpha=0.5, zorder=2)
    ax.scatter([0], [0], marker="+", c="0.4", s=70, zorder=5)
    ax.scatter([], [], c="teal", s=18, label=r"prime, $\mathbb{CH}^2$ radius")
    ax.scatter([], [], c="crimson", s=18, label=r"prime, $\mathbb{CP}^2$ radius")
    ax.plot([], [], color="crimson", lw=1, label="same node, shared ray (two readings)")
    ax.set_aspect("equal"); ax.axis("off"); ax.set_xlim(-1.02, 1.02); ax.set_ylim(-1.02, 1.02)
    ax.set_title("Overlay (shared axis): each node's two readings on one ray\n"
                 "same angle = same node; radius gap = the CH$^2$/CP$^2$ difference", fontsize=10)
    ax.legend(loc="lower center", fontsize=7, frameon=False, bbox_to_anchor=(0.5, -0.08))

    fig.suptitle("CP$^2$ on a CH$^2$-compatible axis (same angle $=\\arg(a+bi)$): the two faces overlay node-by-node",
                 fontsize=12, y=1.0)
    fig.tight_layout(rect=[0, 0, 1, 0.94])
    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "cp2-overlay.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)

if __name__ == "__main__":
    main()
