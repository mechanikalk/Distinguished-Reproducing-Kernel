#!/usr/bin/env python3
"""
prime_families_v3_compare.py
==================================================================
Three framings of the SAME re-derived geometry (families = true geodesic/hyperbola
arcs), side by side for comparison:

  Panel A -- Basepoint-centered Cayley:  w = (z - z0)/(z - conj(z0)),  z0 = i*k.
             Centers the populated lattice region; families still EXACT circles.
  Panel B -- Plain Cayley zoomed:        w = (z - i)/(z + i),  axes cropped to the
             populated lobe so the arcs fill the frame.
  Panel C -- Upper half-plane directly:  z = a + bi, b>0.  Geodesics are vertical
             lines + semicircles on the real axis; constant-offset families are
             slanted straight lines (the standard SL2 / modular picture).

All panels: prime nodes red, composite grey, labeled by norm; family arcs drawn
(odd d crimson = prime-bearing, even d grey).

Output: ../pdf/prime-families-v3-compare.png
==================================================================
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import atan2, hypot, sqrt
import os

def isprime(n): return n >= 2 and all(n % i for i in range(2, int(n**0.5) + 1))

LIM = 11
NORM_MAX = 2 * LIM * LIM
Z0K = 3   # basepoint z0 = i*Z0K for panel A centering

def fit_circle(pts):
    A = []; bb = []
    for (x, y) in pts:
        A.append([x, y, 1]); bb.append(-(x * x + y * y))
    sol, *_ = np.linalg.lstsq(np.array(A), np.array(bb), rcond=None)
    D, E, F = sol
    cx, cy = -D / 2, -E / 2
    r2 = cx * cx + cy * cy - F
    return (cx, cy, sqrt(r2)) if r2 > 1e-9 else None

def arc_through(pts_w, clip_unit=True, npts=400):
    P = [(x, y) for (x, y) in pts_w]
    if len(P) < 3:
        return [p[0] for p in P], [p[1] for p in P]
    fc = fit_circle(P)
    if fc is None:
        return [p[0] for p in P], [p[1] for p in P]
    cx, cy, R = fc
    angs = sorted(atan2(y - cy, x - cx) for (x, y) in P)
    gaps = [(angs[i + 1] - angs[i], i) for i in range(len(angs) - 1)]
    gaps.append((2 * np.pi - (angs[-1] - angs[0]), len(angs) - 1))
    gmax, gi = max(gaps)
    if gi == len(angs) - 1:
        tt = np.linspace(angs[0], angs[-1], npts)
    else:
        tt = np.linspace(angs[gi + 1], angs[gi] + 2 * np.pi, npts)
    xs = cx + R * np.cos(tt); ys = cy + R * np.sin(tt)
    if clip_unit:
        keep = (xs * xs + ys * ys) <= 1.0
        xs = np.where(keep, xs, np.nan); ys = np.where(keep, ys, np.nan)
    return list(xs), list(ys)

def gnodes(b_positive_only=False):
    for a in range(-LIM, LIM + 1):
        for b in range(-LIM, LIM + 1):
            if a == 0 and b == 0: continue
            if b_positive_only and b <= 0: continue
            N = a * a + b * b
            if N > NORM_MAX: continue
            yield a, b, N

# ---------- embeddings ----------
def emb_centered(a, b):
    z = complex(a, b); z0 = complex(0, Z0K)
    den = z - z0.conjugate()
    if abs(den) < 1e-9: return None
    w = (z - z0) / den; return (w.real, w.imag)

def emb_cayley(a, b):
    z = complex(a, b); den = z + 1j
    if abs(den) < 1e-9: return None
    w = (z - 1j) / den; return (w.real, w.imag)

def emb_uhp(a, b):
    return (float(a), float(b))   # straight to UHP coords

def draw_panel(ax, emb, title, disk=True, b_pos=False, uhp=False):
    if disk:
        ax.add_patch(plt.Circle((0, 0), 1.0, fill=False, color="black", lw=1.2, zorder=5))
    # family arcs
    for d in range(-2 * LIM, 2 * LIM + 1):
        nd = []
        for a in range(-(LIM + abs(d)) - 2, LIM + abs(d) + 3):
            b = a + d; N = a * a + b * b
            if N < 1 or N > NORM_MAX: continue
            if b_pos and b <= 0: continue
            w = emb(a, b)
            if w is not None: nd.append(w)
        if len(nd) < 2: continue
        odd = (d % 2 != 0)
        col = "crimson" if odd else "0.78"
        if uhp:
            # in UHP a family is a straight slanted line: just connect sorted by a
            nd_sorted = sorted(nd, key=lambda p: p[0])
            xs = [p[0] for p in nd_sorted]; ys = [p[1] for p in nd_sorted]
            ax.plot(xs, ys, color=col, lw=(0.8 if odd else 0.5), alpha=0.32, zorder=2)
        else:
            xs, ys = arc_through(nd, clip_unit=disk)
            ax.plot(xs, ys, color=col, lw=(0.8 if odd else 0.5), alpha=0.32, zorder=2)
    # nodes + labels
    for a, b, N in gnodes(b_positive_only=b_pos):
        w = emb(a, b)
        if w is None: continue
        x, y = w
        if disk and x * x + y * y > 1.0: continue
        if isprime(N):
            ax.scatter([x], [y], c="crimson", s=24, zorder=4, edgecolors="k", linewidths=0.3)
            ax.annotate(str(N), (x, y), fontsize=3.6, color="crimson", ha="center",
                        va="bottom", zorder=6, weight="bold")
        else:
            ax.scatter([x], [y], c="0.6", s=7, zorder=3, alpha=0.5)
    ax.set_aspect("equal"); ax.set_title(title, fontsize=9)
    if uhp:
        ax.set_xlim(-LIM - 0.5, LIM + 0.5); ax.set_ylim(0, LIM + 0.5)
        ax.axhline(0, color="0.4", lw=1.0); ax.set_xlabel("a"); ax.set_ylabel("b")
        ax.set_yticks(range(0, LIM + 1, 2)); ax.set_xticks(range(-LIM, LIM + 1, 4))
    else:
        ax.axis("off")

def main():
    fig, axes = plt.subplots(1, 3, figsize=(22, 7.6))

    draw_panel(axes[0], emb_centered,
               r"A. basepoint-centered Cayley  $w=\frac{z-z_0}{z-\bar z_0}$, $z_0=%di$"%Z0K + "\nfamilies exact circles, lattice centered", disk=True)
    draw_panel(axes[1], emb_cayley,
               r"B. plain Cayley  $w=\frac{z-i}{z+i}$ (zoomed)"+"\nexact circles, cropped to populated lobe", disk=True)
    axes[1].set_xlim(-0.15, 1.02); axes[1].set_ylim(-0.95, 0.95)
    draw_panel(axes[2], emb_uhp,
               "C. upper half-plane (z=a+bi, b>0)\ngeodesics = vert. lines + semicircles; families = slanted lines",
               disk=False, b_pos=True, uhp=True)

    fig.suptitle("Three framings of the re-derived family geometry (each family = a true geodesic/hyperbola curve)",
                 fontsize=12, y=1.0)
    fig.tight_layout(rect=[0, 0, 1, 0.94])
    out = os.path.join(os.path.dirname(__file__), "..", "pdf", "prime-families-v3-compare.png")
    out = os.path.abspath(out)
    fig.savefig(out, dpi=150, bbox_inches="tight")
    print("wrote", out)

if __name__ == "__main__":
    main()
