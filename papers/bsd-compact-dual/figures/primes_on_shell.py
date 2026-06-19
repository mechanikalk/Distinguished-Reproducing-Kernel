#!/usr/bin/env python3
"""
primes_on_shell.py
==================================================================
Places the Gaussian primes on the CH^2 depth shell using the COSH depth law.

Geometry (faithful, every coordinate is a real quantity):
  - radius = geodesic radius r, recovered from the depth law
        Theta = 3 log cosh(r/2) = (3/2) log(norm)
        => cosh(r/2) = sqrt(norm)  =>  r = 2 arccosh(sqrt(norm)).
    Plotted on a LINEAR r-scale so the hyperbolic crowding is visible, not crushed
    against the boundary (the bug of using rho = tanh(r/2) directly at these norms).
  - angle  = the node's true arithmetic argument arg(a+bi).
  - rings r=1,2,3,... are equal geodesic steps; equal r-steps are MULTIPLICATIVE
    (cosh) steps in norm -- that multiplicative crowding is the cosh signature,
    which a plain log-spiral does NOT have.

red  = Gaussian primes (irreducible nodes);  grey = composite nodes.

Output: ../pdf/primes-on-shell.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import atan2, acosh, sqrt
import os

def gauss_prime(a, b):
    n = a*a + b*b
    if a == 0 or b == 0:
        m = abs(a + b)
        return m > 1 and m % 4 == 3 and all(m % d for d in range(2, int(m**0.5) + 1))
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))

LIM = 20

def geodesic_r(norm):
    # the cosh law inverted: cosh(r/2) = sqrt(norm)  ->  r = 2 arccosh(sqrt(norm))
    return 2 * acosh(sqrt(norm))

rmax = geodesic_r(2 * LIM * LIM)

def to_disk(a, b):
    norm = a*a + b*b
    if norm == 0:
        return 0, 0
    rad = geodesic_r(norm) / rmax * 0.97   # LINEAR in geodesic r
    ang = atan2(b, a)
    return rad * np.cos(ang), rad * np.sin(ang)

def main():
    fig, ax = plt.subplots(figsize=(9.8, 9.8))

    # depth rings at integer geodesic r (equal r-steps; each is a multiplicative jump in norm)
    for rr in range(1, int(rmax) + 1):
        rad = rr / rmax * 0.97
        ax.add_patch(plt.Circle((0, 0), rad, fill=False, color="0.9", lw=0.6, zorder=0))
    for rr in range(2, int(rmax) + 1, 2):
        rad = rr / rmax * 0.97
        norm_here = np.cosh(rr / 2.0) ** 2
        ax.annotate(f"$r$={rr}\n(norm$\\approx${norm_here:.0f})", (0, rad),
                    fontsize=5.5, color="0.55", ha="center", va="bottom", zorder=0)

    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0:
                continue
            x, y = to_disk(a, b)
            if gauss_prime(a, b):
                ax.scatter([x], [y], c="crimson", s=34, zorder=4,
                           edgecolors="k", linewidths=0.25)
            else:
                ax.scatter([x], [y], c="0.55", s=15, zorder=2, alpha=0.65)

    ax.add_patch(plt.Circle((0, 0), 0.97, fill=False, color="black", lw=1.3))
    ax.scatter([0], [0], marker="+", c="0.3", s=90, zorder=5)
    ax.set_xlim(-1.02, 1.02); ax.set_ylim(-1.02, 1.02)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title("Primes on the CH$^2$ shell: radius = geodesic $r$ from the COSH law\n"
                 r"$\Theta=3\log\cosh(r/2)$, so $r=2\,\mathrm{arccosh}(\sqrt{\mathrm{norm}})$; angle $=\arg(a+bi)$"
                 "\nrings = equal geodesic steps; equal $r$-steps are multiplicative (cosh) steps in norm",
                 fontsize=10.5)
    ax.scatter([], [], c="crimson", s=34, label="Gaussian prime (irreducible node)")
    ax.scatter([], [], c="0.55", s=15, label="composite node")
    ax.legend(loc="lower center", fontsize=8.5, frameon=False, bbox_to_anchor=(0.5, -0.015))

    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "primes-on-shell.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)

if __name__ == "__main__":
    main()
