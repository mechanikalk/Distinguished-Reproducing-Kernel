"""Reproduce the manuscript's illustrative finite spectra; not a proof certificate."""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parents[1]
out = root / "figures"
out.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9,
    "axes.labelsize": 10,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
})
fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.1, 3.25), gridspec_kw={"width_ratios": [1.45, 1]})
colors = plt.colormaps["viridis"](np.linspace(0.08, 0.85, 6))
rows = []
for N, color in enumerate(colors):
    d = np.arange(N + 1, dtype=float)
    J = np.diag(-(2*d + 3)*(d + 2))
    if N:
        j = np.arange(N, dtype=float)
        off = (j + 3) * np.sqrt((j + 1)*(j + 2))
        J += np.diag(off, 1) + np.diag(off, -1)
    mu = np.linalg.eigvalsh(J)
    assert np.max(mu) < -1
    tau = 0.5 * np.sqrt(-1-mu)
    if N == 0:
        assert np.allclose(mu, [-6])
    if N == 1:
        assert np.allclose(mu, [(-21-3*np.sqrt(17))/2, (-21+3*np.sqrt(17))/2])
    ax.scatter(mu, np.full_like(mu, N), color=color, s=26, zorder=3)
    bx.scatter(np.full(2*len(tau), 0.5), np.concatenate([-tau, tau]),
               color=color, s=25, zorder=3, label=f"$N={N}$")
    rows.append({"N": N, "casimir": mu.tolist(), "positive_imaginary_part": tau.tolist()})
ax.axvline(-1, color="#8b3333", lw=0.9, ls="--")
ax.set(xlabel=r"Casimir parameter $\mu$", ylabel=r"Cutoff $N$",
       yticks=range(6), ylim=(-0.5, 5.5), title="(a) Finite Casimir spectra")
ax.grid(axis="y", alpha=0.18)
bx.axvline(0.5, color="#88949e", lw=0.8, zorder=1)
bx.axhline(0, color="#a8afb5", lw=0.6, zorder=1)
bx.set(xlabel=r"$\mathrm{Re}\,z$", ylabel=r"$\mathrm{Im}\,z$",
       xticks=[0, 0.5, 1], xlim=(-0.1, 1.1), title="(b) Endpoint zeros")
bx.legend(loc="center left", bbox_to_anchor=(1.02, 0.5), frameon=False,
          handletextpad=0.25, borderaxespad=0, fontsize=8)
fig.tight_layout(w_pad=2.3)
fig.savefig(out / "finite-boundary-spectra.pdf", bbox_inches="tight")
fig.savefig(out / "finite-boundary-spectra.png", dpi=180, bbox_inches="tight")
(out / "finite-boundary-spectra.json").write_text(json.dumps(rows, indent=2)+"\n")
print(f"Saved spectra for {len(rows)} cutoffs; {sum(r['N']+1 for r in rows)} Casimir roots.")
