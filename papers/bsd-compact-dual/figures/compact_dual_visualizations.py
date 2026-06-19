#!/usr/bin/env python3
"""
Generate schematic visualizations of the compact dual object CH2/CP2.

These figures are projection diagrams.  CH2 and CP2 are four-real-dimensional
spaces, so the images use a shared radial coordinate rather than pretending to
be literal embeddings.

Outputs are written to ../pdf:
  compact-dual-radial-contrast-overlay.png
  compact-dual-metric-factor-overlay.png
  compact-dual-shell-overlay.png
  compact-dual-one-object-overlay.png
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Circle, FancyArrowPatch, Wedge


HERE = Path(__file__).resolve().parent
OUT = (HERE / ".." / "pdf").resolve()
OUT.mkdir(parents=True, exist_ok=True)

BLUE = "#2364aa"
RED = "#c44536"
GOLD = "#d99a21"
GREEN = "#2a9d8f"
DARK = "#1f2933"
GRAY = "#6b7280"
LIGHT = "#e5e7eb"


def theta_u(u: np.ndarray) -> np.ndarray:
    """Shared compact-dual contrast in the compact coordinate u."""
    return -1.5 * np.log1p(-u)


def metric_factor(u: np.ndarray) -> np.ndarray:
    """Shared radial blowup factor in the compact coordinate u."""
    return 1.0 / (1.0 - u) ** 2


def setup_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "mathtext.fontset": "dejavusans",
            "axes.edgecolor": "#111827",
            "axes.labelcolor": "#111827",
            "xtick.color": "#111827",
            "ytick.color": "#111827",
            "figure.facecolor": "white",
            "axes.facecolor": "white",
            "savefig.facecolor": "white",
        }
    )


def save(fig: plt.Figure, name: str) -> None:
    path = OUT / name
    fig.savefig(path, dpi=220, bbox_inches="tight")
    print(f"wrote {path}")


def contrast_overlay() -> None:
    u = np.linspace(0, 0.985, 900)
    y = theta_u(u)

    fig, ax = plt.subplots(figsize=(10.8, 6.0))
    ax.plot(u, y, color=DARK, lw=2.7, label=r"shared profile $-\frac{3}{2}\log(1-u)$")
    ax.fill_between(u, 0, y, color="#eef2ff", alpha=0.8)

    levels = [0.25, 0.50, 0.75, 0.90, 0.97]
    for level in levels:
        ax.axvline(level, color=LIGHT, lw=1)
        ax.text(
            level,
            0.08,
            f"u={level:.2f}",
            rotation=90,
            va="bottom",
            ha="right",
            fontsize=8,
            color=GRAY,
        )

    ax.scatter([0], [0], s=55, c=GREEN, zorder=5)
    ax.text(0.015, 0.08, "fixed locus", fontsize=9, color=GREEN, weight="bold")

    ax.annotate(
        r"$\mathbb{CH}^2$: $u=\|z\|^2\to 1$ is the CR boundary",
        xy=(0.965, theta_u(np.array([0.965]))[0]),
        xytext=(0.50, 5.2),
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.6),
        color=BLUE,
        fontsize=10,
    )
    ax.annotate(
        r"$\mathbb{CP}^2$: $u=\rho^2/(1+\rho^2)\to 1$ is projective infinity",
        xy=(0.92, theta_u(np.array([0.92]))[0]),
        xytext=(0.25, 4.2),
        arrowprops=dict(arrowstyle="->", color=RED, lw=1.6),
        color=RED,
        fontsize=10,
    )

    ax.set_xlim(0, 1.0)
    ax.set_ylim(0, 6.3)
    ax.set_xlabel(r"shared compact-dual coordinate $u$")
    ax.set_ylabel(r"contrast $\Theta(u)$")
    ax.set_title("Radial contrast overlay: one curve, two endpoint readings", pad=12)
    ax.legend(frameon=False, loc="upper left")
    ax.grid(axis="y", color="#f1f5f9", lw=0.8)

    # Add a small dual axis with representative chart values.
    top = ax.secondary_xaxis("top")
    top.set_xlabel(r"CH2 chart: $r_{\mathrm{CH}}=\sqrt{u}$    |    CP2 chart: $\rho=\sqrt{u/(1-u)}$")
    top.set_xticks([0.0, 0.25, 0.50, 0.75, 0.90, 0.97])
    top.set_xticklabels(["0", ".50 | .58", ".71 | 1", ".87 | 1.73", ".95 | 3", ".98 | 5.69"], fontsize=8)

    save(fig, "compact-dual-radial-contrast-overlay.png")
    plt.close(fig)


def metric_overlay() -> None:
    u = np.linspace(0, 0.97, 800)
    y = metric_factor(u)

    fig, ax = plt.subplots(figsize=(10.8, 6.0))
    ax.plot(u, y, color=DARK, lw=2.5, label=r"radial factor $(1-u)^{-2}$")
    ax.set_yscale("log")
    ax.fill_between(u, 1, y, color="#fff7ed", alpha=0.9)

    ax.annotate(
        "noncompact reading:\nmetric stiffens toward boundary",
        xy=(0.88, metric_factor(np.array([0.88]))[0]),
        xytext=(0.46, 180),
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.5),
        color=BLUE,
        fontsize=10,
    )
    ax.annotate(
        "compact reading:\nsame endpoint is a finite projective cap",
        xy=(0.74, metric_factor(np.array([0.74]))[0]),
        xytext=(0.18, 52),
        arrowprops=dict(arrowstyle="->", color=RED, lw=1.5),
        color=RED,
        fontsize=10,
    )

    for level in [0.25, 0.50, 0.75, 0.90, 0.97]:
        ax.axvline(level, color=LIGHT, lw=1)

    ax.set_xlim(0, 1)
    ax.set_ylim(1, 1500)
    ax.set_xlabel(r"shared compact-dual coordinate $u$")
    ax.set_ylabel("radial metric factor (log scale)")
    ax.set_title("Metric-factor overlay: same radial weight, different endpoint meaning", pad=12)
    ax.legend(frameon=False, loc="upper left")
    ax.grid(axis="y", color="#f1f5f9", lw=0.8, which="both")

    save(fig, "compact-dual-metric-factor-overlay.png")
    plt.close(fig)


def shell_overlay() -> None:
    fig, ax = plt.subplots(figsize=(8.2, 8.2))
    ax.set_aspect("equal")
    ax.axis("off")

    # Shared shells in the compact coordinate u.  Radius on the drawing is sqrt(u).
    shells = [0.12, 0.28, 0.45, 0.62, 0.78, 0.90, 0.97]
    for i, u in enumerate(shells):
        r = math.sqrt(u) * 0.93
        ax.add_patch(Circle((0, 0), r, fill=False, lw=1.15, color=GRAY, alpha=0.55))
        if i % 2 == 0:
            # A few short arcs to hint at Hopf/contact fibers on S3 shells.
            for start in [20, 140, 260]:
                ax.add_patch(
                    Wedge(
                        (0, 0),
                        r,
                        start,
                        start + 38,
                        width=0.006,
                        color=GREEN,
                        alpha=0.55,
                    )
                )

    ax.add_patch(Circle((0, 0), 0.93, fill=False, lw=2.2, color=DARK))
    ax.add_patch(Circle((0, 0), 0.045, color=GREEN, alpha=0.9))
    ax.text(0, -0.095, "fixed locus", ha="center", va="top", color=GREEN, fontsize=9, weight="bold")

    # Two endpoint labels on the same outer ring.
    ax.annotate(
        r"$\mathbb{CH}^2$ reading:" + "\nCR/contact boundary",
        xy=(-0.66, 0.66),
        xytext=(-1.22, 1.07),
        arrowprops=dict(arrowstyle="->", lw=1.5, color=BLUE),
        color=BLUE,
        fontsize=11,
        ha="left",
    )
    ax.annotate(
        r"$\mathbb{CP}^2$ reading:" + "\nprojective cap " + r"$\mathbb{CP}^1_\infty$",
        xy=(0.66, 0.66),
        xytext=(0.48, 1.07),
        arrowprops=dict(arrowstyle="->", lw=1.5, color=RED),
        color=RED,
        fontsize=11,
        ha="left",
    )

    ax.text(
        0,
        1.58,
        "Shell overlay in shared coordinate u",
        ha="center",
        va="center",
        fontsize=15,
        weight="bold",
        color=DARK,
    )
    ax.text(
        0,
        1.42,
        "same shells; CH2 approaches a boundary, CP2 closes through projective infinity",
        ha="center",
        va="center",
        fontsize=9.5,
        color=GRAY,
    )

    ax.text(
        0,
        -1.18,
        "green arcs are schematic Hopf/contact phase directions on S3 shells",
        ha="center",
        fontsize=9,
        color=GRAY,
    )
    ax.set_xlim(-1.35, 1.35)
    ax.set_ylim(-1.30, 1.68)

    save(fig, "compact-dual-shell-overlay.png")
    plt.close(fig)


def one_object_overlay() -> None:
    fig, ax = plt.subplots(figsize=(12, 7.2))
    ax.set_aspect("equal")
    ax.axis("off")

    # Central object disk.
    ax.add_patch(Circle((0, 0), 1.0, fill=True, color="#f8fafc", ec=DARK, lw=2.0))
    for u in [0.18, 0.36, 0.56, 0.76, 0.91]:
        ax.add_patch(Circle((0, 0), math.sqrt(u), fill=False, color="#cbd5e1", lw=1.0))

    ax.text(0, 0.25, r"$K_\varepsilon(z,w)=(1-\varepsilon\langle z,w\rangle)^{-3}$", ha="center", fontsize=14)
    ax.text(0, 0.05, r"$\varepsilon\in\{+1,-1\}$", ha="center", fontsize=12, color=GRAY)
    ax.text(0, -0.18, "one compact-dual object", ha="center", fontsize=13, weight="bold", color=DARK)

    # Readings as side labels, not separate objects.
    ax.add_patch(FancyArrowPatch((-0.25, 0.0), (-2.15, 0.0), arrowstyle="->", mutation_scale=18, lw=1.8, color=BLUE))
    ax.add_patch(FancyArrowPatch((0.25, 0.0), (2.15, 0.0), arrowstyle="->", mutation_scale=18, lw=1.8, color=RED))

    ax.text(-3.15, 0.48, r"$\varepsilon=+1$", ha="center", fontsize=12, color=BLUE, weight="bold")
    ax.text(-3.15, 0.27, r"noncompact presentation", ha="center", fontsize=11, color=BLUE)
    ax.text(-3.15, 0.06, r"$\mathbb{CH}^2$", ha="center", fontsize=18, color=BLUE, weight="bold")
    ax.text(-3.15, -0.23, "open ball\nboundary contrast", ha="center", fontsize=10, color=BLUE)

    ax.text(3.15, 0.48, r"$\varepsilon=-1$", ha="center", fontsize=12, color=RED, weight="bold")
    ax.text(3.15, 0.27, r"compact presentation", ha="center", fontsize=11, color=RED)
    ax.text(3.15, 0.06, r"$\mathbb{CP}^2$", ha="center", fontsize=18, color=RED, weight="bold")
    ax.text(3.15, -0.23, "projective closure\nfinite cap", ha="center", fontsize=10, color=RED)

    # Overlay coordinate strip.
    strip_y = -1.45
    ax.plot([-3.0, 3.0], [strip_y, strip_y], color=DARK, lw=1.6)
    for u in [0.0, 0.25, 0.50, 0.75, 0.90, 0.98]:
        x = -3.0 + 6.0 * u
        ax.plot([x, x], [strip_y - 0.05, strip_y + 0.05], color=DARK, lw=1)
        ax.text(x, strip_y - 0.16, f"{u:.2f}", ha="center", fontsize=8, color=GRAY)
    ax.text(0, strip_y + 0.20, r"shared radial coordinate $u$", ha="center", fontsize=11, color=DARK)
    ax.text(-2.05, strip_y + 0.46, r"CH2: $u=\|z\|^2$", ha="center", fontsize=10, color=BLUE)
    ax.text(2.05, strip_y + 0.46, r"CP2: $u=\rho^2/(1+\rho^2)$", ha="center", fontsize=10, color=RED)

    ax.text(
        0,
        1.35,
        "Compact dual overlay: one object, two signed presentations",
        ha="center",
        fontsize=15,
        weight="bold",
        color=DARK,
    )
    ax.text(
        0,
        1.16,
        "The plots share u.  The endpoint u=1 is read as a CH2 boundary or as the CP2 projective cap.",
        ha="center",
        fontsize=9.5,
        color=GRAY,
    )

    ax.set_xlim(-4.25, 4.25)
    ax.set_ylim(-1.85, 1.55)

    save(fig, "compact-dual-one-object-overlay.png")
    plt.close(fig)


def main() -> None:
    setup_style()
    contrast_overlay()
    metric_overlay()
    shell_overlay()
    one_object_overlay()


if __name__ == "__main__":
    main()
