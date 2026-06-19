#!/usr/bin/env python3
"""
primes_on_shell_labeled.py
==================================================================
Labeled version of primes_on_shell.py: same faithful COSH-law geometry,
but each Gaussian-prime point is annotated with its value a+bi and its norm.

Geometry (every coordinate is a real quantity):
  - radius = geodesic radius r from the cosh depth law
        Theta = 3 log cosh(r/2) = (3/2) log(norm)
        => cosh(r/2) = sqrt(norm) => r = 2 arccosh(sqrt(norm)),
    plotted on a LINEAR r-scale (un-crushed).
  - angle  = true arithmetic argument arg(a+bi).
  - rings r=1,2,3,... = equal geodesic steps = multiplicative (cosh) steps in norm.

Labels: each prime a+bi annotated; smaller LIM than the unlabeled version so the
labels are legible.  Toggle LABEL_NORM to label by norm instead of by a+bi.

Output: ../pdf/primes-on-shell-labeled.png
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

LIM = 12            # single-number (norm) labels are compact; a wider window stays legible
LABEL_NORM = False  # False -> label as a+bi ; True -> label as the norm a^2+b^2

def geodesic_r(norm):
    return 2 * acosh(sqrt(norm))

rmax = geodesic_r(2 * LIM * LIM)

def to_disk(a, b):
    norm = a*a + b*b
    if norm == 0:
        return 0, 0
    rad = geodesic_r(norm) / rmax * 0.95
    ang = atan2(b, a)
    return rad * np.cos(ang), rad * np.sin(ang)

def gauss_label(a, b):
    if LABEL_NORM:
        return str(a*a + b*b)
    # format a+bi compactly
    if b == 0:
        return f"{a}"
    if a == 0:
        return f"{b}i" if abs(b) != 1 else ("i" if b == 1 else "-i")
    bi = (f"{b}i" if abs(b) != 1 else ("i" if b == 1 else "-i"))
    sign = "+" if b > 0 else "-"
    return f"{a}{sign}{bi.lstrip('-')}"

def value_label(a, b):
    """The actual pipeline values for the prime node a+bi:
       N = norm a^2+b^2;  depth Theta = (3/2) ln N;  CH2 kernel K- = N^{3/2};
       time t = S = rho^2 = 1 - 1/N.  (Single rank-1 node => on the null cone.)"""
    import math as _m
    N = a*a + b*b
    Theta = 1.5 * _m.log(N)
    Kminus = N ** 1.5
    t = 1.0 - 1.0 / N
    # compact multi-line label: the a+bi, then N, Theta, K-, t
    return (f"{gauss_label(a,b)}\n"
            f"N={N}\n"
            r"$\Theta$=" + f"{Theta:.2f}\n"
            r"$K_-$=" + f"{Kminus:.0f}\n"
            f"t={t:.3f}")

def main():
    fig, ax = plt.subplots(figsize=(12, 12))

    # depth rings at integer geodesic r
    for rr in range(1, int(rmax) + 1):
        rad = rr / rmax * 0.95
        ax.add_patch(plt.Circle((0, 0), rad, fill=False, color="0.9", lw=0.6, zorder=0))
    for rr in range(1, int(rmax) + 1):
        rad = rr / rmax * 0.95
        norm_here = np.cosh(rr / 2.0) ** 2
        ax.annotate(f"$r$={rr} (N$\\approx${norm_here:.0f})", (0, rad),
                    fontsize=6, color="0.6", ha="center", va="bottom", zorder=0)

    # Each node gets a POINT marker plus its norm N labeled just beside it.
    # Primes red, composites grey.
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0:
                continue
            x, y = to_disk(a, b)
            N = a * a + b * b
            rr = (x * x + y * y) ** 0.5
            ox, oy = (x / rr * 0.028, y / rr * 0.028) if rr > 1e-9 else (0, 0.03)
            if gauss_prime(a, b):
                ax.scatter([x], [y], c="crimson", s=40, zorder=4,
                           edgecolors="k", linewidths=0.3)
                ax.annotate(str(N), (x + ox, y + oy), fontsize=5.5, color="crimson",
                            ha="center", va="center", zorder=5, weight="bold")
            else:
                ax.scatter([x], [y], c="0.6", s=12, zorder=2, alpha=0.55)
                ax.annotate(str(N), (x + ox, y + oy), fontsize=4.0, color="0.55",
                            ha="center", va="center", zorder=3)

    ax.add_patch(plt.Circle((0, 0), 0.95, fill=False, color="black", lw=1.3))
    ax.scatter([0], [0], marker="+", c="0.3", s=90, zorder=5)
    ax.set_xlim(-1.04, 1.04); ax.set_ylim(-1.04, 1.04)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title("Gaussian nodes on the CH$^2$ shell, labeled by norm $N$\n"
                 r"radius = geodesic $r$ from $\Theta=3\log\cosh(r/2)$, $r=2\,\mathrm{arccosh}(\sqrt{\mathrm{N}})$;  angle $=\arg(a+bi)$"
                 "\neach node printed as its norm $N=a^2+b^2$:  red bold $=$ Gaussian prime,  grey $=$ composite",
                 fontsize=11)
    ax.annotate("red bold = prime norm", (-0.35, -1.0), fontsize=8.5, color="crimson",
                ha="center", va="center", weight="bold")
    ax.annotate("grey = composite norm", (0.35, -1.0), fontsize=8.5, color="0.55",
                ha="center", va="center")
    ax.set_ylim(-1.06, 1.04)

    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "primes-on-shell-labeled.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)

if __name__ == "__main__":
    main()
