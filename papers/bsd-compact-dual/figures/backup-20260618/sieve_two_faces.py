#!/usr/bin/env python3
"""
sieve_two_faces.py
==================================================================
The sieve as the overlay of the two faces of the compact-dual object.

Mechanism (registration / self-dual coincidence):
  Each integer n is placed at its position on BOTH faces:
    - CH^2 face (noncompact): radius from the cosh depth law, r = 2 arccosh(sqrt(n)),
      rho = tanh(r/2); kernel K_- = (1-rho^2)^-3 = n^{3/2}.
    - CP^2 face (compact dual, rho -> i rho): the SAME node, kernel
      K_+ = (1+rho^2)^-3, and the discrete band/admissibility reading.
  A node is SELF-DUAL (its two-face readings coincide / register) exactly when its
  node-admissibility (coprimality) circulant on Z/n has exactly TWO distinct
  eigenvalues -- the maximal-spacing fixed-locus condition.  By the prime paper
  that is PRECISELY primality.  Composites split into >= 3 levels: the two faces
  disagree about the node's band, so it does NOT register.

  Overlay sieve: keep the coincident (self-dual) nodes -> the primes survive,
  the composites are struck out.  This is the Sieve of Eratosthenes recast as the
  registration of the compact-dual faces.

Three panels: (1) CP^2 face, (2) both faces in registration, (3) the overlay sieve.

Output: ../pdf/sieve-two-faces.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import acosh, sqrt, tanh, cos, sin, pi, gcd
import os

NMAX = 60   # integers 2..NMAX placed as nodes

def two_eigenvalue(n):
    """The self-dual / coincidence test: node-admissibility circulant on Z/n has
       exactly two distinct eigenvalues (Ramanujan sums c_n(m)) iff n is prime."""
    levels = set()
    for m in range(n):
        s = sum(cos(2 * pi * m * k / n) for k in range(n) if gcd(k, n) == 1)
        levels.add(round(s, 6))
    return len(levels) == 2

# radial coordinates of node n on the two faces
def r_geodesic(n):
    return 2 * acosh(sqrt(n))
RMAX = r_geodesic(NMAX)

def rho_of(n):
    return tanh(r_geodesic(n) / 2.0)   # = sqrt(1 - 1/n)

def angle_of(n):
    # a genuine angular coordinate: spread by residue so the structure is visible;
    # for the registration the angle is the SAME on both faces (that is the point).
    return 2 * pi * ((n * 0.61803398875) % 1.0)   # golden-ratio spread, identical on both faces

def ch2_xy(n):
    # noncompact: radius = geodesic r (linear, un-crushed), shared angle
    rad = r_geodesic(n) / RMAX * 0.95
    a = angle_of(n)
    return rad * cos(a), rad * sin(a)

def cp2_xy(n):
    # compact dual: rho -> i rho closes the boundary; compact radius saturates.
    # use rho_c = rho / sqrt(1+rho^2)-type compactification so the rim is the closing point.
    rho = rho_of(n)
    Rc = (rho / sqrt(1 + rho * rho)) / (1 / sqrt(2)) * 0.95   # normalized so it fills the disk
    a = angle_of(n)
    return Rc * cos(a), Rc * sin(a)

def main():
    fig, axes = plt.subplots(1, 3, figsize=(20, 7.2))
    primes = [n for n in range(2, NMAX + 1) if two_eigenvalue(n)]
    comps = [n for n in range(2, NMAX + 1) if not two_eigenvalue(n)]

    # ---- Panel 1: CP^2 face ----
    ax = axes[0]
    ax.add_patch(plt.Circle((0, 0), 0.95, fill=False, color="black", lw=1.2, ls="--"))
    for n in comps:
        x, y = cp2_xy(n); ax.scatter([x], [y], c="0.6", s=18, alpha=0.6, zorder=2)
    for n in primes:
        x, y = cp2_xy(n); ax.scatter([x], [y], c="indianred", s=34, zorder=3, edgecolors="k", linewidths=0.3)
    ax.scatter([0], [0], marker="+", c="0.4", s=80)
    ax.set_title(r"$\mathbb{CP}^2$ face (compact dual, $\rho\to i\rho$)"+"\nboundary closes; discrete band readout", fontsize=10)
    ax.set_aspect("equal"); ax.axis("off"); ax.set_xlim(-1.02, 1.02); ax.set_ylim(-1.02, 1.02)

    # ---- Panel 2: both faces in registration (same node, two radii, shared angle) ----
    ax = axes[1]
    ax.add_patch(plt.Circle((0, 0), 0.95, fill=False, color="black", lw=1.0))
    for n in range(2, NMAX + 1):
        xh, yh = ch2_xy(n); xc, yc = cp2_xy(n)
        # connector showing the two readings of the SAME node along its shared angular ray
        col = "crimson" if two_eigenvalue(n) else "0.75"
        ax.plot([xh, xc], [yh, yc], color=col, lw=0.5, alpha=0.6, zorder=1)
        ax.scatter([xh], [yh], c="teal", s=10, zorder=2)        # CH2 reading
        ax.scatter([xc], [yc], c="indianred", s=10, zorder=2)   # CP2 reading
    ax.scatter([], [], c="teal", s=18, label=r"$\mathbb{CH}^2$ reading")
    ax.scatter([], [], c="indianred", s=18, label=r"$\mathbb{CP}^2$ reading")
    ax.plot([], [], color="crimson", lw=1, label="self-dual (readings register) = PRIME")
    ax.set_title("Both faces in registration\n(same node, two readings on its shared ray)", fontsize=10)
    ax.set_aspect("equal"); ax.axis("off"); ax.set_xlim(-1.02, 1.02); ax.set_ylim(-1.02, 1.02)
    ax.legend(loc="lower center", fontsize=7, frameon=False, ncol=1, bbox_to_anchor=(0.5, -0.08))

    # ---- Panel 3: the overlay sieve -- keep the coincident (self-dual) nodes ----
    ax = axes[2]
    ax.add_patch(plt.Circle((0, 0), 0.95, fill=False, color="black", lw=1.2))
    for n in comps:
        # struck out: faint x at the CH2 position
        x, y = ch2_xy(n)
        ax.scatter([x], [y], marker="x", c="0.7", s=20, alpha=0.6, zorder=2)
    for n in primes:
        x, y = ch2_xy(n)
        ax.scatter([x], [y], c="crimson", s=42, zorder=3, edgecolors="k", linewidths=0.3)
        ax.annotate(str(n), (x, y), fontsize=6, ha="center", va="center", color="white", zorder=4)
    ax.scatter([0], [0], marker="+", c="0.4", s=80)
    ax.scatter([], [], c="crimson", s=42, label="self-dual coincidence = PRIME (survives)")
    ax.scatter([], [], marker="x", c="0.7", s=20, label="readings split = composite (struck out)")
    ax.set_title("The overlay sieve\nkeep the self-dual coincidences = primes survive", fontsize=10)
    ax.set_aspect("equal"); ax.axis("off"); ax.set_xlim(-1.02, 1.02); ax.set_ylim(-1.02, 1.02)
    ax.legend(loc="lower center", fontsize=7, frameon=False, bbox_to_anchor=(0.5, -0.06))

    fig.suptitle("The sieve as the overlay of the two compact-dual faces: "
                 "primes = nodes whose CH$^2$ and CP$^2$ readings coincide (self-dual / 2-eigenvalue); "
                 "composites split and are struck out", fontsize=12, y=1.0)
    fig.tight_layout(rect=[0, 0, 1, 0.94])
    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "sieve-two-faces.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)
    print("primes (self-dual survivors):", primes)

if __name__ == "__main__":
    main()
