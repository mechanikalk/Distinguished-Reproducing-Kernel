#!/usr/bin/env python3
"""
Formal 3D-slice visualizations for the compact dual object CH2/CP2.

The spaces CH2 and CP2 are four-real-dimensional.  This script takes the real
three-dimensional slice

    Im(z2) = 0,
    (x, y, t) = (Re z1, Im z1, Re z2),

and visualizes the resulting 3D ball/shell object.  It also projects that 3D
slice onto several 2D faces, including a stereographic projection.

Outputs are written to ../pdf:
  compact-dual-3d-slices.png
  compact-dual-slice-projections.png
"""

from __future__ import annotations

from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
import numpy as np


HERE = Path(__file__).resolve().parent
OUT = (HERE / ".." / "pdf").resolve()
OUT.mkdir(parents=True, exist_ok=True)

BLUE = "#2364aa"
RED = "#c44536"
GREEN = "#2a9d8f"
DARK = "#1f2933"
GRAY = "#6b7280"
LIGHT = "#cbd5e1"


def sphere(radius: float = 1.0, n_u: int = 80, n_v: int = 40):
    u = np.linspace(0, 2 * np.pi, n_u)
    v = np.linspace(0, np.pi, n_v)
    x = radius * np.outer(np.cos(u), np.sin(v))
    y = radius * np.outer(np.sin(u), np.sin(v))
    z = radius * np.outer(np.ones_like(u), np.cos(v))
    return x, y, z


def circle_points(radius: float, plane: str, n: int = 300):
    th = np.linspace(0, 2 * np.pi, n)
    c = np.cos(th)
    s = np.sin(th)
    if plane == "xy":
        return radius * c, radius * s, np.zeros_like(th)
    if plane == "xz":
        return radius * c, np.zeros_like(th), radius * s
    if plane == "yz":
        return np.zeros_like(th), radius * c, radius * s
    raise ValueError(plane)


def style_3d(ax, title: str):
    ax.set_title(title, pad=12, fontsize=11, weight="bold", color=DARK)
    ax.set_box_aspect((1, 1, 1))
    ax.set_xlim(-1.05, 1.05)
    ax.set_ylim(-1.05, 1.05)
    ax.set_zlim(-1.05, 1.05)
    ax.set_xlabel("x = Re z1", labelpad=-2)
    ax.set_ylabel("y = Im z1", labelpad=-2)
    ax.set_zlabel("t = Re z2", labelpad=-2)
    ax.tick_params(labelsize=7, pad=-2)
    ax.view_init(elev=22, azim=38)
    ax.grid(False)
    ax.xaxis.pane.set_facecolor((1, 1, 1, 0))
    ax.yaxis.pane.set_facecolor((1, 1, 1, 0))
    ax.zaxis.pane.set_facecolor((1, 1, 1, 0))


def add_3d_note(ax, text: str, color: str):
    ax.text2D(
        0.04,
        0.88,
        text,
        transform=ax.transAxes,
        fontsize=8,
        color=color,
        bbox={
            "boxstyle": "round,pad=0.35",
            "facecolor": "white",
            "edgecolor": LIGHT,
            "alpha": 0.88,
        },
    )


def draw_shells(ax, color: str, shells, dashed_boundary: bool = False):
    # Three great circles on each shell make the slice visibly 3D.
    for r in shells:
        alpha = 0.20 + 0.45 * r
        for plane in ("xy", "xz", "yz"):
            x, y, z = circle_points(r, plane)
            ax.plot(x, y, z, color=color, alpha=alpha, lw=0.9)

    # Outer boundary/cap.
    for plane in ("xy", "xz", "yz"):
        x, y, z = circle_points(1.0, plane)
        ax.plot(
            x,
            y,
            z,
            color=color,
            alpha=0.85,
            lw=1.9,
            ls="--" if dashed_boundary else "-",
        )


def draw_transparent_sphere(ax, color: str, alpha: float):
    x, y, z = sphere(1.0, 70, 35)
    ax.plot_surface(x, y, z, color=color, alpha=alpha, linewidth=0, shade=False)


def slice_figure():
    fig = plt.figure(figsize=(16, 6.2))
    gs = fig.add_gridspec(1, 3, wspace=0.04)
    axes = [fig.add_subplot(gs[0, i], projection="3d") for i in range(3)]

    shells = [0.25, 0.45, 0.65, 0.82, 0.94]

    # CH2 slice: actual open unit 3-ball in the chosen slice.
    ax = axes[0]
    draw_transparent_sphere(ax, BLUE, 0.055)
    draw_shells(ax, BLUE, shells, dashed_boundary=True)
    add_3d_note(
        ax,
        "slice: Im z2 = 0\nx^2 + y^2 + t^2 < 1\nouter S2 is a slice of the S3 CR boundary",
        color=BLUE,
    )
    style_3d(ax, "CH2 slice: open 3-ball")

    # CP2 affine slice: compactified affine R3 chart using R=rho/sqrt(1+rho^2).
    ax = axes[1]
    draw_transparent_sphere(ax, RED, 0.065)
    draw_shells(ax, RED, shells, dashed_boundary=False)
    add_3d_note(
        ax,
        "affine slice compact coordinate\nR = rho / sqrt(1 + rho^2)\nouter S2 represents the CP1 infinity cap in this slice",
        color=RED,
    )
    style_3d(ax, "CP2 affine slice: compact cap")

    # One-object overlay: same slice, endpoint read two ways.
    ax = axes[2]
    draw_transparent_sphere(ax, GRAY, 0.040)
    draw_shells(ax, BLUE, shells, dashed_boundary=True)
    draw_shells(ax, RED, [0.33, 0.56, 0.76, 0.90], dashed_boundary=False)
    ax.scatter([0], [0], [0], c=GREEN, s=48, depthshade=False)
    add_3d_note(
        ax,
        "same 3D slice, same endpoint sphere\nblue: CH2 boundary reading\nred: CP2 projective cap reading",
        color=DARK,
    )
    style_3d(ax, "Compact dual overlay: one slice")

    fig.suptitle(
        "Formal 3D slice of the compact dual object: Im(z2)=0",
        fontsize=15,
        weight="bold",
        color=DARK,
        y=0.98,
    )
    path = OUT / "compact-dual-3d-slices.png"
    fig.savefig(path, dpi=220, bbox_inches="tight")
    print(f"wrote {path}")
    plt.close(fig)


def shell_point_cloud(shells, n_theta=160, n_phi=80):
    pts = []
    theta = np.linspace(0, 2 * np.pi, n_theta)
    phi = np.linspace(0.08, np.pi - 0.08, n_phi)
    for r in shells:
        x = r * np.outer(np.cos(theta), np.sin(phi))
        y = r * np.outer(np.sin(theta), np.sin(phi))
        z = r * np.outer(np.ones_like(theta), np.cos(phi))
        pts.append((r, x.ravel(), y.ravel(), z.ravel()))
    return pts


def stereographic_from_north(x, y, z):
    # Project from north pole (0,0,1) to the plane z=0.
    den = 1.0 - z
    mask = den > 0.04
    return x[mask] / den[mask], y[mask] / den[mask]


def projection_figure():
    shells = [0.35, 0.55, 0.75, 0.90]
    pts = shell_point_cloud(shells)

    fig, axes = plt.subplots(2, 2, figsize=(11, 10.6))
    panels = [
        ("xy", "front face projection: (x,y)"),
        ("xz", "side face projection: (x,t)"),
        ("yz", "side face projection: (y,t)"),
        ("stereo", "stereographic projection from north pole"),
    ]

    for ax, (kind, title) in zip(axes.ravel(), panels):
        ax.set_aspect("equal")
        ax.set_title(title, fontsize=11, weight="bold", color=DARK)
        ax.axis("off")
        if kind != "stereo":
            ax.add_patch(plt.Circle((0, 0), 1.0, fill=False, color=DARK, lw=1.4))
            for r, x, y, z in pts:
                if kind == "xy":
                    px, py = x, y
                elif kind == "xz":
                    px, py = x, z
                else:
                    px, py = y, z
                ax.scatter(px, py, s=0.25, c=BLUE, alpha=0.22)
                ax.add_patch(plt.Circle((0, 0), r, fill=False, color=RED, lw=0.8, alpha=0.35))
            ax.set_xlim(-1.05, 1.05)
            ax.set_ylim(-1.05, 1.05)
        else:
            for r, x, y, z in pts:
                sx, sy = stereographic_from_north(x, y, z)
                ax.scatter(sx, sy, s=0.25, c=BLUE, alpha=0.18)
            for radius in [0.5, 1.0, 2.0, 4.0]:
                ax.add_patch(plt.Circle((0, 0), radius, fill=False, color=RED, lw=0.8, alpha=0.28))
            ax.set_xlim(-4.2, 4.2)
            ax.set_ylim(-4.2, 4.2)
            ax.text(
                0,
                -4.55,
                "near the north endpoint, the projection opens the cap to infinity",
                ha="center",
                fontsize=8,
                color=GRAY,
            )

    fig.suptitle(
        "2D projections of the same 3D slice: orthographic faces and stereographic face",
        fontsize=14,
        weight="bold",
        color=DARK,
        y=0.98,
    )
    path = OUT / "compact-dual-slice-projections.png"
    fig.savefig(path, dpi=220, bbox_inches="tight")
    print(f"wrote {path}")
    plt.close(fig)


def style_3d_simple(ax, title: str):
    ax.set_title(title, pad=10, fontsize=14, weight="bold", color=DARK)
    ax.set_box_aspect((1, 1, 1))
    ax.set_xlim(-1.03, 1.03)
    ax.set_ylim(-1.03, 1.03)
    ax.set_zlim(-1.03, 1.03)
    ax.view_init(elev=23, azim=40)
    ax.set_axis_off()


def draw_shells_simple(ax, color: str, dashed_boundary: bool = False):
    for r, lw, alpha in ((0.55, 1.6, 0.52), (0.84, 1.8, 0.68)):
        for plane in ("xy", "xz", "yz"):
            x, y, z = circle_points(r, plane)
            ax.plot(x, y, z, color=color, alpha=alpha, lw=lw)

    for plane in ("xy", "xz", "yz"):
        x, y, z = circle_points(1.0, plane)
        ax.plot(
            x,
            y,
            z,
            color=color,
            alpha=0.92,
            lw=2.7,
            ls="--" if dashed_boundary else "-",
        )


def simple_slice_figure():
    fig = plt.figure(figsize=(17, 6.5))
    gs = fig.add_gridspec(1, 3, wspace=0.02)
    axes = [fig.add_subplot(gs[0, i], projection="3d") for i in range(3)]

    ax = axes[0]
    draw_transparent_sphere(ax, BLUE, 0.075)
    draw_shells_simple(ax, BLUE, dashed_boundary=True)
    add_3d_note(ax, "CH2 reading\nopen unit 3-ball\nendpoint = boundary", BLUE)
    style_3d_simple(ax, "CH2 slice")

    ax = axes[1]
    draw_transparent_sphere(ax, RED, 0.085)
    draw_shells_simple(ax, RED, dashed_boundary=False)
    add_3d_note(ax, "CP2 reading\naffine compact slice\nendpoint = projective cap", RED)
    style_3d_simple(ax, "CP2 slice")

    ax = axes[2]
    draw_transparent_sphere(ax, GRAY, 0.045)
    draw_shells_simple(ax, BLUE, dashed_boundary=True)
    draw_shells_simple(ax, RED, dashed_boundary=False)
    ax.scatter([0], [0], [0], c=GREEN, s=70, depthshade=False)
    add_3d_note(ax, "same slice\nblue boundary reading\nred cap reading", DARK)
    style_3d_simple(ax, "compact-dual overlay")

    fig.suptitle(
        "Simplified 3D slice: Im(z2)=0",
        fontsize=17,
        weight="bold",
        color=DARK,
        y=0.965,
    )
    path = OUT / "compact-dual-3d-slices-simple.png"
    fig.savefig(path, dpi=220, bbox_inches="tight")
    print(f"wrote {path}")
    plt.close(fig)


def large_overlay_figure():
    fig = plt.figure(figsize=(9.5, 9.0))
    ax = fig.add_subplot(111, projection="3d")
    draw_transparent_sphere(ax, GRAY, 0.055)
    draw_shells_simple(ax, BLUE, dashed_boundary=True)
    draw_shells_simple(ax, RED, dashed_boundary=False)
    ax.scatter([0], [0], [0], c=GREEN, s=90, depthshade=False)
    style_3d_simple(ax, "one compact-dual slice")
    ax.text2D(
        0.04,
        0.90,
        "formal slice: Im z2 = 0\nsame endpoint sphere\nCH2: dashed boundary\nCP2: solid cap",
        transform=ax.transAxes,
        fontsize=12,
        color=DARK,
        bbox={
            "boxstyle": "round,pad=0.42",
            "facecolor": "white",
            "edgecolor": LIGHT,
            "alpha": 0.90,
        },
    )
    path = OUT / "compact-dual-overlay-large.png"
    fig.savefig(path, dpi=220, bbox_inches="tight")
    print(f"wrote {path}")
    plt.close(fig)


def simple_projection_figure():
    fig, axes = plt.subplots(2, 2, figsize=(11, 10.6))
    panels = [
        ("xy", "front face: (x,y)"),
        ("xz", "side face: (x,t)"),
        ("yz", "side face: (y,t)"),
        ("stereo", "stereographic face"),
    ]

    for ax, (kind, title) in zip(axes.ravel(), panels):
        ax.set_aspect("equal")
        ax.set_title(title, fontsize=13, weight="bold", color=DARK)
        ax.axis("off")
        if kind != "stereo":
            ax.add_patch(plt.Circle((0, 0), 1.0, fill=False, color=DARK, lw=2.0))
            for radius in (0.42, 0.68, 0.88):
                ax.add_patch(plt.Circle((0, 0), radius, fill=False, color=BLUE, lw=1.5, alpha=0.72))
                ax.add_patch(plt.Circle((0, 0), radius * 0.94, fill=False, color=RED, lw=1.3, alpha=0.45))
            ax.scatter([0], [0], s=36, c=GREEN)
            ax.set_xlim(-1.08, 1.08)
            ax.set_ylim(-1.08, 1.08)
        else:
            for radius in (0.55, 1.0, 1.8, 3.2):
                ax.add_patch(plt.Circle((0, 0), radius, fill=False, color=BLUE, lw=1.4, alpha=0.62))
            for radius in (0.85, 2.6, 4.0):
                ax.add_patch(plt.Circle((0, 0), radius, fill=False, color=RED, lw=1.2, alpha=0.35))
            ax.scatter([0], [0], s=36, c=GREEN)
            ax.set_xlim(-4.2, 4.2)
            ax.set_ylim(-4.2, 4.2)

    fig.suptitle(
        "Simplified projections of the same 3D slice",
        fontsize=16,
        weight="bold",
        color=DARK,
        y=0.97,
    )
    path = OUT / "compact-dual-slice-projections-simple.png"
    fig.savefig(path, dpi=220, bbox_inches="tight")
    print(f"wrote {path}")
    plt.close(fig)


def main():
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "mathtext.fontset": "dejavusans",
            "figure.facecolor": "white",
            "axes.facecolor": "white",
        }
    )
    slice_figure()
    projection_figure()
    simple_slice_figure()
    large_overlay_figure()
    simple_projection_figure()


if __name__ == "__main__":
    main()
