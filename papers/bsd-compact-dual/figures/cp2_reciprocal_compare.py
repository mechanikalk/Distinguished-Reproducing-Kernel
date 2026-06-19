#!/usr/bin/env python3
"""
cp2_reciprocal_compare.py
==================================================================
CP^2 plotted in its RECIPROCAL space, two ways, for comparison -- following the
material-science real<->reciprocal (Fourier/Brillouin) convention: the ANGLE
(direction) is preserved, the RADIAL magnitude inverts (large real spacing <->
small reciprocal spacing).  This is the right handling of the angle: arg(a+bi) is
kept; only the radius reciprocates.

Version 1 (radial reciprocal):
  CH^2 radius = geodesic r_- = 2 arccosh(sqrt N)  (the cosh shell).
  CP^2 radius = reciprocal magnitude ~ 1/sqrt(N)  (so deep CH^2 nodes sit near the
  CP^2 center and shallow ones near the rim -- the radius inverts), SAME angle.
  Overlay: a composite N=ab is where the reciprocal positions of its divisors
  combine; primes have no such combination.

Version 2 (frequency-lattice / Ramanujan sieve):
  Plot the actual FREQUENCY content.  Node n supports frequencies 2*pi*m/n; the
  node-admissibility (coprimality) spectrum is the Ramanujan sum c_n(m).  In a
  1-D reciprocal axis (frequency f in [0,1)), each n marks the points m/n.
  COMPOSITES: their divisor d<n makes the sublattice {m/d} land ON points already
  hit by smaller n -> COINCIDENCES.  PRIMES: m/p hits fresh points -> GAPS.
  The coincidence pattern IS the sieve in reciprocal (frequency) space.

Two panels (V1 disk overlay, V2 frequency-lattice sieve).
Output: ../pdf/cp2-reciprocal-compare.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import atan2, acosh, sqrt, cos, sin, pi, gcd
import os

def gauss_prime(a, b):
    n = a * a + b * b
    if a == 0 or b == 0:
        m = abs(a + b)
        return m > 1 and m % 4 == 3 and all(m % d for d in range(2, int(m**0.5) + 1))
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))

def is_prime(n): return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))

LIM = 14

def r_ch(N): return 2 * acosh(sqrt(N))
RCH = r_ch(2 * LIM * LIM)

def main():
    fig, axes = plt.subplots(1, 2, figsize=(17, 8))

    # ===== Version 1: CP^2 reading placed so it COINCIDES with CH^2 divisor points =====
    # Materials real<->reciprocal done correctly: both faces live on ONE ruler (same
    # radial scale r_ch, same angle), and the dual reading of a node lands ON TOP OF
    # the CH^2 point of its reduced factor.  Composites therefore become COINCIDENT
    # with the (green) CH^2 point of a divisor; primes have no proper factor so their
    # dual reading collapses to the center -- they do NOT register on any composite.
    ax = axes[0]
    ax.add_patch(plt.Circle((0, 0), 0.97, fill=False, color="black", lw=1.2))

    def xy_at(N, ang):
        """A point on the SHARED ruler: CH^2 radius of norm N at angle ang."""
        if N <= 1:
            return 0.0, 0.0
        rad = r_ch(N) / RCH * 0.95
        return rad * cos(ang), rad * sin(ang)

    def gauss_prime_divisor_node(a, b):
        """Find an ACTUAL Gaussian-prime divisor node g=(ga,gb) of a+bi, so the CP^2
           image lands on a real lattice point that is itself prime.  Among the unit
           associates of each prime divisor (g, ig, -g, -ig) we pick the one whose
           ANGLE is CLOSEST to the composite's own ray arg(a+bi) -- otherwise the scan
           order biases every landing into the left half-plane.  Tie-break: larger norm
           (the divisor closest to z, for a clean landing)."""
        import math
        z = complex(a, b)
        zang = math.atan2(b, a)
        best = None  # (ga,gb,gn, angdiff)
        for ga in range(-LIM, LIM + 1):
            for gb in range(-LIM, LIM + 1):
                if ga == 0 and gb == 0: continue
                gn = ga * ga + gb * gb
                if gn <= 1 or gn >= a * a + b * b: continue
                if not gauss_prime(ga, gb): continue
                q = z / complex(ga, gb)
                if abs(q.real - round(q.real)) < 1e-9 and abs(q.imag - round(q.imag)) < 1e-9:
                    gang = math.atan2(gb, ga)
                    d = abs((gang - zang + math.pi) % (2 * math.pi) - math.pi)  # angular distance
                    cand = (ga, gb, gn, d)
                    # prefer smallest angular distance; tie-break larger norm
                    if best is None or (d < best[3] - 1e-9) or (abs(d - best[3]) < 1e-9 and gn > best[2]):
                        best = cand
        return best[:3] if best else None   # (ga,gb,norm) or None

    # --- Pass 1: collect every CH^2 anchor (with primality) and every CP^2 image. ---
    anchors = {}    # (round(x,5),round(y,5)) -> is this anchor a PRIME node?
    ch_pts = []     # (x,y,prime,N,a,b)
    cp_pts = []     # (x,y,N,a,b) green CP^2 images (composites only)
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0: continue
            N = a * a + b * b
            ang = atan2(b, a)
            prime = gauss_prime(a, b)
            xh, yh = xy_at(N, ang)
            anchors[(round(xh, 5), round(yh, 5))] = anchors.get((round(xh, 5), round(yh, 5)), False) or prime
            ch_pts.append((xh, yh, prime, N, a, b))
            if not prime:
                g = gauss_prime_divisor_node(a, b)
                if g is not None:
                    ga, gb, gn = g
                    xc, yc = xy_at(gn, atan2(gb, ga))   # land on the prime factor's OWN node
                    cp_pts.append((xc, yc, N, a, b, xh, yh))

    # --- Pass 2: a CP^2 image is a TRUE coincidence when it lands on top of a CH^2
    #     anchor.  Flag specially the ones that land on a PRIME anchor. ---
    def key(x, y): return (round(x, 5), round(y, 5))


    # CH^2 anchors
    for (xh, yh, prime, N, a, b) in ch_pts:
        if prime:
            ax.scatter([xh], [yh], c="crimson", s=26, zorder=4, edgecolors="k", linewidths=0.3)
        else:
            ax.scatter([xh], [yh], c="0.6", s=8, alpha=0.5, zorder=2)

    # CP^2 images, recolored at true coincidences
    coinc_prime = 0; coinc_any = 0
    for (xc, yc, N, a, b, xh, yh) in cp_pts:
        k = key(xc, yc)
        on_anchor = k in anchors
        on_prime = anchors.get(k, False)
        if on_prime:
            # GREEN lands ON A PRIME CH^2 anchor -> the coincidence you asked to recolor
            ax.scatter([xc], [yc], c="gold", s=46, zorder=6,
                       edgecolors="k", linewidths=0.5, marker="*")
            coinc_prime += 1
        elif on_anchor:
            # green coincides with a (composite) anchor
            ax.scatter([xc], [yc], c="darkorange", s=26, zorder=5,
                       edgecolors="k", linewidths=0.3)
            coinc_any += 1
        else:
            ax.scatter([xc], [yc], c="forestgreen", s=22, zorder=3,
                       edgecolors="k", linewidths=0.25, alpha=0.85)

    ax.scatter([0], [0], marker="+", c="0.4", s=70, zorder=7)
    ax.scatter([], [], marker="*", c="gold", s=60, edgecolors="k", linewidths=0.5,
               label=r"COINCIDENT: $\mathbb{CP}^2$ image lands ON a prime $\mathbb{CH}^2$ point")
    ax.scatter([], [], c="darkorange", s=26, edgecolors="k", linewidths=0.3,
               label=r"$\mathbb{CP}^2$ image coincident with a composite anchor")
    ax.scatter([], [], c="crimson", s=22, edgecolors="k", linewidths=0.3,
               label=r"prime: no factor, dual reading $\to$ center")
    ax.scatter([], [], c="0.6", s=10, label=r"composite $\mathbb{CH}^2$ anchor (norm $N$)")
    ax.scatter([], [], c="forestgreen", s=22, edgecolors="k", linewidths=0.25,
               label=r"$\mathbb{CP}^2$ image with no prime-node landing in window")
    ax.set_aspect("equal"); ax.axis("off"); ax.set_xlim(-1.03, 1.03); ax.set_ylim(-1.18, 1.03)
    ax.set_title("Version 1 -- reciprocal reading on a shared ruler (materials real$\\leftrightarrow$reciprocal):\n"
                 "a composite's $\\mathbb{CP}^2$ image lands ON an actual Gaussian-PRIME node (gold stars = coincidences);\n"
                 "grey hops show composite$\\to$its prime factor; primes have no prime divisor, so no coincidence lands on them from themselves", fontsize=9.0)
    ax.legend(loc="lower center", fontsize=6.8, frameon=False, bbox_to_anchor=(0.5, -0.02))
    print(f"V1 coincidences: {coinc_prime} green-on-PRIME, {coinc_any} green-on-composite")

    # ===== Version 2: frequency-lattice sieve (Ramanujan / reciprocal frequency) =====
    ax = axes[1]
    NMAX = 40
    # For each n on a row, mark frequencies m/n for m=1..n-1 (the reciprocal lattice of period n).
    # Color a frequency point by whether it is a FRESH hit (first n to land there) or a COINCIDENCE.
    seen = {}   # frequency (as a reduced fraction) -> first n that hit it
    rows = []
    for n in range(2, NMAX + 1):
        rows.append(n)
    for n in rows:
        y = n
        for m in range(1, n):
            f = m / n
            key = (m // gcd(m, n), n // gcd(m, n))   # reduced fraction identifies the frequency
            fresh = key not in seen
            if fresh: seen[key] = n
            # plot: fresh = filled, coincidence = open/struck
            if fresh:
                ax.scatter([f], [y], s=10, c=("crimson" if is_prime(n) else "teal"), zorder=3)
            else:
                ax.scatter([f], [y], s=8, facecolors="none", edgecolors="0.7", linewidths=0.4, zorder=2)
    # mark prime rows
    for n in rows:
        if is_prime(n):
            ax.annotate(f"{n} (prime)", (1.005, n), fontsize=5.5, color="crimson", va="center", ha="left")
        else:
            ax.annotate(f"{n}", (1.005, n), fontsize=5.0, color="0.6", va="center", ha="left")
    ax.set_xlim(-0.02, 1.12); ax.set_ylim(1, NMAX + 1)
    ax.set_xlabel("reciprocal frequency  $f = m/n$", fontsize=9)
    ax.set_ylabel("node $n$", fontsize=9)
    ax.set_title("Version 2 -- frequency-lattice sieve (reciprocal / Ramanujan):\n"
                 "filled = fresh frequency; open = coincidence (a divisor's period already landed)\n"
                 "PRIME rows are all-fresh (no divisor); composite rows hit coincidences", fontsize=9.5)
    ax.scatter([], [], c="crimson", s=12, label="fresh frequency on a prime row")
    ax.scatter([], [], c="teal", s=12, label="fresh frequency on a composite row")
    ax.scatter([], [], facecolors="none", edgecolors="0.7", s=12, label="coincidence (sieve strike)")
    ax.legend(loc="upper left", fontsize=6.5, frameon=False)

    fig.suptitle("CP$^2$ in reciprocal space, two ways (angle handled materials-style: direction kept, radius inverts)",
                 fontsize=12, y=1.0)
    fig.tight_layout(rect=[0, 0, 1, 0.93])
    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "cp2-reciprocal-compare.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)

if __name__ == "__main__":
    main()
