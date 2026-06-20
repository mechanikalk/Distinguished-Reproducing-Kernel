#!/usr/bin/env python3
"""Generate an independent compact-dual prime-node viewer.

The viewer is intentionally standalone.  It lives with the prime-equation paper
and does not import the material or BSD visualizers.  The generated HTML embeds
Gaussian denominator classes, compact-dual node-fiber samples, factorization
edges, and the compact-dual fixed-locus residual

    (K K*)_norm = N(pi)^(1 - 2 sigma).

Output:
    ../figures/compact_dual_prime_viewer.html
"""

from __future__ import annotations

import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
OUT = (HERE / ".." / "figures").resolve()
OUT.mkdir(parents=True, exist_ok=True)

Gaussian = tuple[int, int]
UNITS: tuple[Gaussian, ...] = ((1, 0), (-1, 0), (0, 1), (0, -1))
UNIT_CLASS: Gaussian = (1, 0)


def mul(z: Gaussian, w: Gaussian) -> Gaussian:
    a, b = z
    c, d = w
    return (a * c - b * d, a * d + b * c)


def norm(z: Gaussian) -> int:
    return z[0] * z[0] + z[1] * z[1]


def unit_multiples(z: Gaussian) -> list[Gaussian]:
    return [mul(u, z) for u in UNITS]


def canonical(z: Gaussian) -> Gaussian:
    if z == (0, 0):
        raise ValueError("zero has no denominator class")
    candidates = unit_multiples(z)
    preferred = [w for w in candidates if w[0] > 0 and w[1] >= 0]
    if preferred:
        return min(preferred, key=lambda w: (norm(w), w[0], w[1]))
    right_half = [w for w in candidates if w[0] > 0]
    if right_half:
        return min(right_half, key=lambda w: (norm(w), abs(w[1]), w[0], w[1]))
    upper_axis = [w for w in candidates if w[0] == 0 and w[1] > 0]
    if upper_axis:
        return min(upper_axis, key=lambda w: w[1])
    return min(candidates, key=lambda w: (norm(w), w[0], w[1]))


def quotient(q: Gaussian, a: Gaussian) -> Gaussian | None:
    n = norm(a)
    if n == 0:
        return None
    x, y = q
    r, s = a
    real_num = x * r + y * s
    imag_num = y * r - x * s
    if real_num % n or imag_num % n:
        return None
    return (real_num // n, imag_num // n)


def is_rational_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def format_gaussian(z: Gaussian) -> str:
    a, b = z
    if b == 0:
        return str(a)
    if a == 0:
        if b == 1:
            return "i"
        if b == -1:
            return "-i"
        return f"{b}i"
    sign = "+" if b > 0 else "-"
    coeff = "" if abs(b) == 1 else str(abs(b))
    return f"{a}{sign}{coeff}i"


def gaussian_prime_kind(q: Gaussian) -> str:
    q = canonical(q)
    n = norm(q)
    a, b = q
    if q == UNIT_CLASS:
        return "unit"
    if n == 2:
        return "ramified"
    if b == 0 and is_rational_prime(abs(a)) and abs(a) % 4 == 3:
        return "inert"
    if is_rational_prime(n) and n % 4 == 1:
        return "split"
    return "composite"


def inert_divisor(q: Gaussian) -> int:
    q = canonical(q)
    g = math.gcd(abs(q[0]), abs(q[1]))
    if g < 3:
        return 0
    best = 0
    d = 3
    while d * d <= g:
        if g % d == 0:
            if d % 4 == 3 and is_rational_prime(d):
                best = max(best, d)
            while g % d == 0:
                g //= d
        d += 2
    if g > 1 and g % 4 == 3 and is_rational_prime(g):
        best = max(best, g)
    return best


def rational_divisors(n: int) -> list[int]:
    out: list[int] = []
    for d in range(1, math.isqrt(n) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


def class_factor_pairs(
    q: Gaussian,
    classes_by_norm: dict[int, list[Gaussian]] | None = None,
) -> list[tuple[Gaussian, Gaussian]]:
    q = canonical(q)
    n_q = norm(q)
    pairs: set[tuple[Gaussian, Gaussian]] = set()
    if classes_by_norm is None:
        lim = math.isqrt(n_q)
        candidates = [(ar, ai) for ar in range(-lim, lim + 1) for ai in range(-lim, lim + 1)]
    else:
        candidates = [
            a
            for d in rational_divisors(n_q)
            for a in classes_by_norm.get(d, [])
        ]
    for a in candidates:
        if a == (0, 0):
            continue
        b = quotient(q, a)
        if b is None or b == (0, 0):
            continue
        pairs.add((canonical(a), canonical(b)))
    return sorted(pairs, key=lambda pair: (norm(pair[0]), pair[0], norm(pair[1]), pair[1]))


def minimal_numerators(q: Gaussian, max_count: int = 8) -> list[dict[str, float | int | str]]:
    n = norm(q)
    candidates: list[Gaussian] = [
        (0, 0),
        (1, 0),
        (0, 1),
        (1, 1),
        (2, 0),
        (0, 2),
        (2, 1),
        (1, 2),
        (2, 2),
        (3, 0),
        (0, 3),
    ]
    out: list[dict[str, float | int | str]] = []
    seen: set[Gaussian] = set()
    for p in candidates:
        pnorm = norm(p)
        if pnorm >= n or p in seen:
            continue
        seen.add(p)
        delta = n - pnorm
        theta = 0.0 if delta == n else 1.5 * math.log(n / delta)
        out.append(
            {
                "p": format_gaussian(p),
                "pnorm": pnorm,
                "delta": delta,
                "theta": theta,
                "kernelRatio": (n / delta) ** 3,
            }
        )
        if len(out) >= max_count:
            break
    return out


def generate_data(max_norm: int = 30000) -> dict[str, object]:
    classes: dict[Gaussian, dict[str, object]] = {}
    lim = math.isqrt(max_norm)
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            if (a, b) == (0, 0):
                continue
            q = canonical((a, b))
            n = norm(q)
            if n <= max_norm:
                classes.setdefault(
                    q,
                    {
                        "id": format_gaussian(q),
                        "a": q[0],
                        "b": q[1],
                        "norm": n,
                        "kind": gaussian_prime_kind(q),
                        "inertDivisor": inert_divisor(q),
                    },
                )

    ordered = sorted(classes.values(), key=lambda item: (int(item["norm"]), str(item["id"])))
    by_id = {str(item["id"]): item for item in ordered}
    classes_by_norm: dict[int, list[Gaussian]] = {}
    for item in ordered:
        classes_by_norm.setdefault(int(item["norm"]), []).append((int(item["a"]), int(item["b"])))

    for item in ordered:
        q = (int(item["a"]), int(item["b"]))
        factors = class_factor_pairs(q, classes_by_norm)
        item["tau"] = len(factors)
        item["prime"] = item["kind"] in {"ramified", "split", "inert"}
        item["nontrivialFactors"] = [
            [format_gaussian(x), format_gaussian(y)]
            for x, y in factors
            if x != UNIT_CLASS and y != UNIT_CLASS
        ][:8]
        item["fiber"] = minimal_numerators(q)

    primes = [item for item in ordered if item["prime"]]
    edges = []
    for item in ordered:
        if item["kind"] == "composite":
            for left, right in item["nontrivialFactors"][:3]:
                if left in by_id and right in by_id:
                    edges.append({"from": left, "to": str(item["id"]), "via": right})
                    edges.append({"from": right, "to": str(item["id"]), "via": left})

    return {
        "maxNorm": max_norm,
        "classes": ordered,
        "primes": primes,
        "edges": edges,
        "kindCounts": {
            "ramified": sum(1 for item in ordered if item["kind"] == "ramified"),
            "split": sum(1 for item in ordered if item["kind"] == "split"),
            "inert": sum(1 for item in ordered if item["kind"] == "inert"),
            "composite": sum(1 for item in ordered if item["kind"] == "composite"),
        },
    }


HTML = r"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>Compact-Dual Prime Node Viewer</title>
  <style>
    :root {
      --ink: #172033;
      --muted: #64748b;
      --line: #d8dee9;
      --panel: #f8fafc;
      --paper: #ffffff;
      --split: #dc2626;
      --inert: #f97316;
      --ramified: #7c3aed;
      --composite: #64748b;
      --node: #2563eb;
      --green: #16a34a;
      --inert-handle: #0891b2;
      --motif-square: #22c55e;
      --motif-run3: #2563eb;
      --motif-run4: #f59e0b;
      --motif-split: #a855f7;
      --cycle: #14b8a6;
    }
    html, body {
      margin: 0;
      min-height: 100%;
      font-family: ui-sans-serif, system-ui, -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
      color: var(--ink);
      background: var(--paper);
    }
    main {
      display: grid;
      grid-template-columns: minmax(740px, 1fr) 370px;
      gap: 14px;
      padding: 14px;
      min-height: 100vh;
      box-sizing: border-box;
    }
    .stage {
      position: relative;
      min-height: 720px;
      border: 1px solid var(--line);
      border-radius: 10px;
      overflow: hidden;
      background: linear-gradient(180deg, #fff 0%, #f8fafc 100%);
    }
    canvas {
      display: block;
      width: 100%;
      height: 100%;
      min-height: 720px;
      cursor: grab;
    }
    canvas:active { cursor: grabbing; }
    .toolbar {
      position: absolute;
      z-index: 3;
      top: 10px;
      left: 10px;
      right: 10px;
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 7px;
      padding: 8px;
      border: 1px solid rgba(203, 213, 225, 0.92);
      border-radius: 8px;
      background: rgba(255, 255, 255, 0.90);
      box-shadow: 0 12px 28px rgba(15, 23, 42, 0.08);
      backdrop-filter: blur(10px);
    }
    .toolbar .title {
      font-size: 10px;
      font-weight: 850;
      letter-spacing: 0.06em;
      text-transform: uppercase;
      color: var(--muted);
    }
    button {
      border: 1px solid var(--line);
      border-radius: 6px;
      background: #fff;
      color: var(--ink);
      min-height: 29px;
      padding: 5px 8px;
      font-size: 12px;
      font-weight: 750;
      cursor: pointer;
    }
    button.active {
      border-color: #0f172a;
      background: #0f172a;
      color: #fff;
    }
    select {
      border: 1px solid var(--line);
      border-radius: 6px;
      background: #fff;
      color: var(--ink);
      min-height: 29px;
      padding: 5px 8px;
      font-size: 12px;
      font-weight: 750;
    }
    .range {
      display: grid;
      grid-template-columns: auto minmax(92px, 1fr) auto;
      align-items: center;
      gap: 5px;
      min-width: 185px;
    }
    .range label, .range output {
      color: var(--muted);
      font-size: 10px;
      font-weight: 850;
      letter-spacing: 0.05em;
      text-transform: uppercase;
      white-space: nowrap;
    }
    .range input { width: 100%; }
    .legend {
      position: absolute;
      z-index: 2;
      left: 12px;
      right: 12px;
      bottom: 12px;
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(170px, 1fr));
      gap: 7px 10px;
      padding: 9px 10px;
      border: 1px solid rgba(203, 213, 225, 0.9);
      border-radius: 8px;
      background: rgba(255, 255, 255, 0.84);
      box-shadow: 0 10px 24px rgba(15, 23, 42, 0.07);
      backdrop-filter: blur(10px);
    }
    .legend div {
      color: #334155;
      font-size: 11px;
      line-height: 1.2;
    }
    .swatch {
      display: inline-block;
      width: 22px;
      height: 4px;
      margin-right: 6px;
      border-radius: 99px;
      vertical-align: middle;
      background: var(--ink);
    }
    aside {
      border: 1px solid var(--line);
      border-radius: 10px;
      background: var(--panel);
      padding: 14px;
      overflow: auto;
    }
    h1 {
      margin: 0 0 7px;
      font-size: 21px;
      line-height: 1.15;
    }
    h2 {
      margin: 17px 0 8px;
      color: var(--muted);
      font-size: 12px;
      letter-spacing: 0.08em;
      text-transform: uppercase;
    }
    p {
      margin: 7px 0;
      color: #334155;
      font-size: 13px;
      line-height: 1.45;
    }
    code {
      padding: 1px 4px;
      border-radius: 4px;
      background: #eef2f7;
      color: #0f172a;
      font-size: 12px;
    }
    .card {
      margin-top: 8px;
      padding: 10px;
      border: 1px solid var(--line);
      border-radius: 8px;
      background: #fff;
    }
    .metric {
      display: grid;
      grid-template-columns: 1fr auto;
      gap: 8px;
      align-items: baseline;
      padding: 5px 0;
      border-bottom: 1px solid #e2e8f0;
      font-size: 13px;
    }
    .metric:last-child { border-bottom: 0; }
    .metric b { color: #0f172a; }
    .pill {
      display: inline-block;
      margin: 0 5px 5px 0;
      padding: 3px 7px;
      border-radius: 999px;
      background: #e2e8f0;
      color: #0f172a;
      font-size: 12px;
      font-weight: 750;
    }
    @media (max-width: 1060px) {
      main { grid-template-columns: 1fr; }
      aside { max-height: none; }
    }
  </style>
</head>
<body>
<main>
  <section class="stage">
    <div class="toolbar">
      <span class="title">compact-dual primes</span>
      <button id="viewAll" class="active" type="button">All</button>
      <button id="viewPrimes" type="button">Atoms</button>
      <button id="viewFibers" type="button">Fibers</button>
      <button id="viewSlice" type="button">4D Slice</button>
      <button id="viewPrimeResidual" type="button">Prime Residual</button>
      <button id="viewGECut" type="button">G/E Cut</button>
      <button id="viewGE3D" type="button">G/E 3D</button>
      <button id="viewFamilies" type="button">Families</button>
      <button id="viewCycleBuilder" type="button">Cycle Builder</button>
      <button id="viewResidual" type="button">Fixed Locus</button>
      <button id="auto" type="button">Auto</button>
      <button id="viewNAxis" type="button">N axis</button>
      <button id="inertToggle" type="button">Inert handles</button>
      <button id="patternToggle" type="button">Motifs</button>
      <button id="cycleToggle" type="button">Cycles</button>
      <button id="defectToggle" type="button">Defects</button>
      <button id="wallToggle" type="button">Walls</button>
      <select id="sliceAxis" aria-label="slice axis">
        <option value="x1">axis x1</option>
        <option value="y1">axis y1</option>
        <option value="x2">axis x2</option>
        <option value="y2">axis y2</option>
        <option value="gaussian">axis Gaussian</option>
        <option value="phase">axis phase</option>
      </select>
      <div class="range">
        <label for="normLimit">norm</label>
        <input id="normLimit" type="range" min="25" max="30000" step="25" value="325" />
        <output id="normOut">325</output>
      </div>
      <div class="range">
        <label for="sigma">sigma</label>
        <input id="sigma" type="range" min="0.20" max="0.80" step="0.01" value="0.50" />
        <output id="sigmaOut">0.50</output>
      </div>
      <div class="range">
        <label for="fibers">fiber</label>
        <input id="fibers" type="range" min="1" max="8" step="1" value="5" />
        <output id="fibersOut">5</output>
      </div>
      <div class="range">
        <label for="thetaLevel">Theta</label>
        <input id="thetaLevel" type="range" min="0.10" max="3.00" step="0.05" value="1.20" />
        <output id="thetaOut">1.20</output>
      </div>
      <div class="range">
        <label for="sliceOffset">slice</label>
        <input id="sliceOffset" type="range" min="-0.90" max="0.90" step="0.03" value="0.00" />
        <output id="sliceOut">0.00</output>
      </div>
      <div class="range">
        <label for="eulerCut">Euler</label>
        <input id="eulerCut" type="range" min="-0.90" max="0.90" step="0.03" value="0.00" />
        <output id="eulerOut">0.00</output>
      </div>
      <button id="normScale" type="button">z logN</button>
    </div>
    <canvas id="canvas"></canvas>
    <div class="legend">
      <div><span class="swatch" style="background:var(--ramified)"></span>ramified atom: q = 1+i</div>
      <div><span class="swatch" style="background:var(--split)"></span>split atom: N(q) rational prime</div>
      <div><span class="swatch" style="background:var(--inert)"></span>inert atom: q = p, p = 3 mod 4</div>
      <div><span class="swatch" style="background:var(--node)"></span>fiber height: Theta = 3/2 log(N/Delta)</div>
      <div><span class="swatch" style="background:var(--green)"></span>4D slice: fixed Theta level in C2 cut by one invariant axis</div>
      <div><span class="swatch" style="background:var(--split)"></span>prime residual: prime density minus all-node background on the same slice</div>
      <div><span class="swatch" style="background:var(--inert)"></span>G/E cut: Gaussian and Euler/gap cuts leave a 2D section</div>
      <div><span class="swatch" style="background:var(--node)"></span>G/E 3D: all node samples in Gaussian, Euler/gap, and selectable N height</div>
      <div><span class="swatch" style="background:var(--green)"></span>families: D=b-a, S=a+b, height N(q) or log N(q)</div>
      <div><span class="swatch" style="background:var(--inert-handle)"></span>inert handles: denominator divisible by p = 3 mod 4</div>
      <div><span class="swatch" style="background:var(--motif-square)"></span>motifs: 2x2 atom squares, runs, diagonals, and odd-split pairs in the D/S atom lattice</div>
      <div><span class="swatch" style="background:var(--cycle)"></span>cycles: closed prime-field loops whose edges are valid support motifs</div>
      <div><span class="swatch" style="background:var(--composite)"></span>defects: failed odd-split motif corners, colored by least rational obstruction</div>
      <div><span class="swatch" style="background:var(--node)"></span>walls: shared gcd links between failed corners of the same classifier candidate</div>
    </div>
  </section>
  <aside>
    <h1>Prime Nodes as a Compact-Dual Outcome</h1>
    <p>The viewer starts with compact-dual kernel nodes <code>[p:q;Delta]</code>. The denominator projection <code>pi_K</code> sends each fiber to the Gaussian denominator class <code>[q]</code>. Atom status is then read by the two unit-trivial factorization test.</p>
    <div class="card" id="stats"></div>
    <h2>Selected Node</h2>
    <div class="card" id="selected"></div>
    <h2>Readings</h2>
    <p><b>Left:</b> compact-dual node fibers. Base position is the Gaussian denominator <code>q=a+bi</code>; vertical height is kernel contrast.</p>
    <p><b>4D Slice:</b> fixed <code>Theta</code> gives a level object in <code>R4=C2</code>; the selected invariant axis cuts it to a 3D shell.</p>
    <p><b>Prime Residual:</b> same 4D slice, but angular cells are colored by observed prime-node density minus the expected all-node background density.</p>
    <p><b>G/E Cut:</b> the <code>Theta</code> level is cut first by the Gaussian denominator axis and second by the Euler/gap axis, leaving a 2D compact-dual section.</p>
    <p><b>G/E 3D:</b> all visible node samples are plotted at once with Gaussian coordinate, Euler/gap coordinate, and selectable <code>N(q)</code> or <code>log N(q)</code> height. Hover a point for full node and fiber data.</p>
    <p><b>Families:</b> denominator classes are plotted by <code>D=b-a</code> and <code>S=a+b</code>, with height <code>N(q)</code> or <code>log N(q)</code>. Odd <code>D</code> families are prime-bearing; even <code>D</code> families are structurally composite except the ramified norm-2 case.</p>
    <p><b>Cycle Builder:</b> click a target, then click valid support rectangles. Known defects are marked; rectangles whose support would fail under the target-as-atom assumption are not offered.</p>
    <p><b>N axis:</b> puts the family view on the norm axis, so <code>D</code> and <code>S</code> form the screen-plane grid. Drag to rotate; shift-drag to translate.</p>
    <p><b>Inert handles:</b> when enabled, nodes whose denominator has an inert rational-prime divisor <code>p=3 mod 4</code> are highlighted.</p>
    <p><b>Motifs:</b> highlights local atom patterns in the family field. The detector uses step <code>2</code> in <code>D,S</code>, because the atom lattice has fixed parity, tracks odd splits through <code>rho=11</code>, and applies the finite compact-dual cell check.</p>
    <p><b>Cycles:</b> draws closed loops in the prime field using only motif-supported edges. Larger enclosed area and broader support-family coverage are the cycle-strength reading.</p>
    <p><b>Defects:</b> classifies composite corners by the nearest motif or compact-dual cell radius and by the least obstruction: ramified <code>2</code>, split <code>p=1 mod 4</code>, or inert <code>p=3 mod 4</code>.</p>
    <p><b>Walls:</b> links failed corners in the same classifier candidate when their norms have a nontrivial <code>gcd</code>. This proposes a factor without trial-dividing the selected corner.</p>
    <p><b>Upper right:</b> denominator projection and factorization edges. Atoms are the nodes without nontrivial factorization chords.</p>
    <p><b>Lower right:</b> fixed-locus residual <code>N(pi)^(1-2 sigma)</code>. At <code>sigma=1/2</code>, every prime residual is balanced at 1.</p>
  </aside>
</main>

<script id="compact-dual-prime-data" type="application/json">__DATA__</script>
<script>
(() => {
  const DATA = JSON.parse(document.getElementById("compact-dual-prime-data").textContent);
  const canvas = document.getElementById("canvas");
  const ctx = canvas.getContext("2d");
  const state = {
    mode: "all",
    normLimit: 325,
    sigma: 0.50,
    fiberCount: 5,
    thetaLevel: 1.20,
    sliceOffset: 0.00,
    eulerCut: 0.00,
    normScale: "log",
    inertOverlay: false,
    familyPatterns: false,
    familyCycles: false,
    familyDefects: false,
    familyWalls: false,
    sliceAxis: "x1",
    yaw: -0.72,
    pitch: 0.55,
    panX: 0,
    panY: 0,
    zoom: 1.0,
    auto: false,
    hover: null,
    hoverSample: null,
    hoverKey: null,
    hitRegions: [],
    familyMotifCounts: {squares: 0, runs3: 0, runs4: 0, splitPairs: 0, cellCoveredAtoms: 0, uncoveredAtoms: 0},
    familyCycleCounts: {cycles: 0, coveredAtoms: 0, area: 0, meanArea: 0, supportKinds: 0, target: "none"},
    familyDefectCounts: {candidates: 0, failedCorners: 0, classifiedCorners: 0, pairCandidates: 0, split: 0, inert: 0, ramified: 0, walls: 0, walledCorners: 0},
    familyWallFactors: new Map(),
    familyClassifiers: new Map(),
    cycleTargetId: null,
    cyclePathIds: [],
    cycleLoops: [],
    cycleBuilderCounts: {options: 0, defects: 0, loops: 0, area: 0, radius: 0},
    drag: null
  };

  const colors = {
    ramified: "#7c3aed",
    split: "#dc2626",
    inert: "#f97316",
    composite: "#64748b",
    unit: "#0f172a",
    node: "#2563eb",
    grid: "#dbe3ef",
    ink: "#172033",
    muted: "#64748b",
    green: "#16a34a",
    inertHandle: "#0891b2",
    motifSquare: "#22c55e",
    motifRun3: "#2563eb",
    motifRun4: "#f59e0b",
    motifSplit: "#a855f7",
    cycleFill: "#14b8a6",
    cycleStroke: "#0f766e",
    surplus: "#dc2626",
    deficit: "#2563eb"
  };

  const byId = new Map(DATA.classes.map(d => [d.id, d]));

  const controls = {
    normLimit: document.getElementById("normLimit"),
    normOut: document.getElementById("normOut"),
    sigma: document.getElementById("sigma"),
    sigmaOut: document.getElementById("sigmaOut"),
    fibers: document.getElementById("fibers"),
    fibersOut: document.getElementById("fibersOut"),
    thetaLevel: document.getElementById("thetaLevel"),
    thetaOut: document.getElementById("thetaOut"),
    sliceOffset: document.getElementById("sliceOffset"),
    sliceOut: document.getElementById("sliceOut"),
    eulerCut: document.getElementById("eulerCut"),
    eulerOut: document.getElementById("eulerOut"),
    normScale: document.getElementById("normScale"),
    sliceAxis: document.getElementById("sliceAxis"),
    stats: document.getElementById("stats"),
    selected: document.getElementById("selected"),
    auto: document.getElementById("auto"),
    viewNAxis: document.getElementById("viewNAxis"),
    inertToggle: document.getElementById("inertToggle"),
    patternToggle: document.getElementById("patternToggle"),
    cycleToggle: document.getElementById("cycleToggle"),
    defectToggle: document.getElementById("defectToggle"),
    wallToggle: document.getElementById("wallToggle"),
    viewCycleBuilder: document.getElementById("viewCycleBuilder")
  };

  function activeClasses() {
    return DATA.classes.filter(d => d.norm <= state.normLimit && (state.mode !== "primes" || d.prime));
  }

  function kindLabel(d) {
    if (d.kind === "ramified") return "ramified atom";
    if (d.kind === "split") return "split atom";
    if (d.kind === "inert") return "inert atom";
    if (d.kind === "unit") return "unit";
    return "composite";
  }

  function resize() {
    const rect = canvas.getBoundingClientRect();
    const dpr = Math.max(1, window.devicePixelRatio || 1);
    canvas.width = Math.round(rect.width * dpr);
    canvas.height = Math.round(rect.height * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    draw();
  }

  function panelRects() {
    const w = canvas.clientWidth;
    const h = canvas.clientHeight;
    const top = 150;
    const bottom = 78;
    const gap = 12;
    const usableH = h - top - bottom;
    const leftW = Math.max(420, w * 0.62);
    const rightW = w - leftW - gap * 2;
    const rightH = (usableH - gap) / 2;
    return {
      fibers: {x: 12, y: top, w: leftW - 12, h: usableH},
      lattice: {x: leftW + gap, y: top, w: rightW, h: rightH},
      residual: {x: leftW + gap, y: top + rightH + gap, w: rightW, h: rightH}
    };
  }

  function clear() {
    ctx.clearRect(0, 0, canvas.clientWidth, canvas.clientHeight);
  }

  function roundRect(x, y, w, h, r) {
    ctx.beginPath();
    ctx.moveTo(x + r, y);
    ctx.arcTo(x + w, y, x + w, y + h, r);
    ctx.arcTo(x + w, y + h, x, y + h, r);
    ctx.arcTo(x, y + h, x, y, r);
    ctx.arcTo(x, y, x + w, y, r);
    ctx.closePath();
  }

  function panel(rect, title, subtitle) {
    ctx.save();
    roundRect(rect.x, rect.y, rect.w, rect.h, 9);
    ctx.fillStyle = "rgba(255,255,255,0.82)";
    ctx.strokeStyle = "#d8dee9";
    ctx.lineWidth = 1;
    ctx.fill();
    ctx.stroke();
    ctx.fillStyle = colors.ink;
    ctx.font = "800 13px ui-sans-serif, system-ui";
    ctx.fillText(title, rect.x + 12, rect.y + 22);
    if (subtitle) {
      ctx.fillStyle = colors.muted;
      ctx.font = "11px ui-sans-serif, system-ui";
      ctx.fillText(subtitle, rect.x + 12, rect.y + 39);
    }
    ctx.restore();
  }

  function project3(p, rect) {
    const cy = Math.cos(state.yaw), sy = Math.sin(state.yaw);
    const cp = Math.cos(state.pitch), sp = Math.sin(state.pitch);
    const x1 = cy * p.x - sy * p.y;
    const y1 = sy * p.x + cy * p.y;
    const z1 = p.z;
    const y2 = cp * y1 - sp * z1;
    const z2 = sp * y1 + cp * z1;
    const scale = Math.min(rect.w, rect.h) * 0.35 * state.zoom;
    return {
      x: rect.x + rect.w * 0.50 + x1 * scale + state.panX,
      y: rect.y + rect.h * 0.57 - y2 * scale + state.panY,
      z: z2
    };
  }

  function densityScale(count) {
    return Math.max(0.30, Math.min(1, Math.sqrt(420 / Math.max(1, count))));
  }

  function dotRadius(count, prime, primeBase = 4.2, otherBase = 2.6) {
    const raw = (prime ? primeBase : otherBase) * densityScale(count);
    return Math.max(prime ? 1.45 : 0.85, raw);
  }

  function latticeScale(rect, items) {
    const maxAxis = Math.max(1, ...items.map(d => Math.max(Math.abs(d.a), Math.abs(d.b))));
    const scale = Math.min(rect.w, rect.h) * 0.42 / maxAxis;
    return {scale, maxAxis};
  }

  function drawFibers(rect, items) {
    panel(rect, "compact-dual node fibers", "base: q in Z[i], height: kernel contrast");
    const visible = items.filter(d => d.kind !== "unit");
    const {scale, maxAxis} = latticeScale(rect, visible);
    const depthMax = Math.max(0.02, ...visible.flatMap(d => d.fiber.slice(0, state.fiberCount).map(f => f.theta)));
    const baseZ = -0.45;
    const heightScale = 0.95 / depthMax;
    const center = {x: 0, y: 0, z: baseZ};

    ctx.save();
    ctx.globalAlpha = 0.85;
    ctx.strokeStyle = colors.grid;
    ctx.lineWidth = 1;
    for (let i = -maxAxis; i <= maxAxis; i++) {
      const a = project3({x: -maxAxis / maxAxis, y: i / maxAxis, z: baseZ}, rect);
      const b = project3({x: maxAxis / maxAxis, y: i / maxAxis, z: baseZ}, rect);
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
      const c = project3({x: i / maxAxis, y: -maxAxis / maxAxis, z: baseZ}, rect);
      const d = project3({x: i / maxAxis, y: maxAxis / maxAxis, z: baseZ}, rect);
      ctx.beginPath(); ctx.moveTo(c.x, c.y); ctx.lineTo(d.x, d.y); ctx.stroke();
    }
    const origin = project3(center, rect);
    ctx.fillStyle = colors.ink;
    ctx.beginPath(); ctx.arc(origin.x, origin.y, 3, 0, Math.PI * 2); ctx.fill();
    ctx.restore();

    const segments = [];
    for (const d of visible) {
      const bx = d.a / maxAxis;
      const by = d.b / maxAxis;
      const base = project3({x: bx, y: by, z: baseZ}, rect);
      const fiber = d.fiber.slice(0, state.fiberCount);
      for (let i = 0; i < fiber.length; i++) {
        const f = fiber[i];
        const z = baseZ + f.theta * heightScale;
        const top = project3({x: bx, y: by, z}, rect);
        segments.push({d, f, base, top, z: top.z, index: i});
      }
    }
    segments.sort((a, b) => a.z - b.z);
    for (const s of segments) {
      const alpha = s.d.prime ? 0.82 : 0.24;
      ctx.save();
      ctx.strokeStyle = s.d.prime ? colors.node : colors.composite;
      ctx.globalAlpha = alpha;
      ctx.lineWidth = Math.max(0.45, (s.d.prime ? 1.4 : 0.7) * densityScale(segments.length));
      ctx.beginPath();
      ctx.moveTo(s.base.x, s.base.y);
      ctx.lineTo(s.top.x, s.top.y);
      ctx.stroke();
      ctx.fillStyle = s.index === 0 ? colorFor(s.d) : colors.node;
      ctx.globalAlpha = s.d.prime ? 0.92 : 0.36;
      const r = dotRadius(segments.length, s.d.prime, 4.2, 2.6);
      ctx.beginPath();
      ctx.arc(s.top.x, s.top.y, r, 0, Math.PI * 2);
      ctx.fill();
      ctx.restore();
    }
  }

  function dot4(a, b) {
    return a.reduce((sum, v, i) => sum + v * b[i], 0);
  }

  function norm4(a) {
    return Math.sqrt(Math.max(1e-12, dot4(a, a)));
  }

  function normalize4(a) {
    const n = norm4(a);
    return a.map(v => v / n);
  }

  function subScale4(a, b, s) {
    return a.map((v, i) => v - s * b[i]);
  }

  function axisVector() {
    if (state.sliceAxis === "x1") return [1, 0, 0, 0];
    if (state.sliceAxis === "y1") return [0, 1, 0, 0];
    if (state.sliceAxis === "x2") return [0, 0, 1, 0];
    if (state.sliceAxis === "y2") return [0, 0, 0, 1];
    if (state.sliceAxis === "gaussian") return normalize4([1, 1, 0, 0]);
    return normalize4([0, 1, 0, -1]);
  }

  function gaussianVector() {
    return normalize4([1, 1, 0, 0]);
  }

  function eulerVector(gaussianAxis) {
    const raw = normalize4([0, 0, 1, -1]);
    const v = subScale4(raw, gaussianAxis, dot4(raw, gaussianAxis));
    return normalize4(v);
  }

  function sliceBasis4(axis) {
    const seeds = [
      [1, 0, 0, 0],
      [0, 1, 0, 0],
      [0, 0, 1, 0],
      [0, 0, 0, 1],
      [1, -1, 0, 0],
      [0, 0, 1, -1]
    ];
    const basis = [];
    for (const seed of seeds) {
      let v = subScale4(seed, axis, dot4(seed, axis));
      for (const b of basis) v = subScale4(v, b, dot4(v, b));
      const n = norm4(v);
      if (n > 1e-6) basis.push(v.map(x => x / n));
      if (basis.length === 3) break;
    }
    return basis;
  }

  function sectionBasis4(axisA, axisB) {
    const seeds = [
      [1, 0, 0, 0],
      [0, 1, 0, 0],
      [0, 0, 1, 0],
      [0, 0, 0, 1],
      [1, -1, 0, 0],
      [0, 0, 1, 1]
    ];
    const basis = [];
    for (const seed of seeds) {
      let v = subScale4(seed, axisA, dot4(seed, axisA));
      v = subScale4(v, axisB, dot4(v, axisB));
      for (const b of basis) v = subScale4(v, b, dot4(v, b));
      const n = norm4(v);
      if (n > 1e-6) basis.push(v.map(x => x / n));
      if (basis.length === 2) break;
    }
    return basis;
  }

  function drawCircle3(rect, radius, z, color, alpha, dashed) {
    const pts = [];
    const steps = 160;
    for (let i = 0; i <= steps; i++) {
      const t = Math.PI * 2 * i / steps;
      pts.push(project3({x: radius * Math.cos(t), y: radius * Math.sin(t), z}, rect));
    }
    ctx.save();
    ctx.strokeStyle = color;
    ctx.globalAlpha = alpha;
    ctx.lineWidth = 1.2;
    if (dashed) ctx.setLineDash([5, 5]);
    ctx.beginPath();
    pts.forEach((p, i) => i ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y));
    ctx.stroke();
    ctx.restore();
  }

  function collectSliceSamples(items, rho, offset, axis, basis, sliceRadius) {
    const samples = [];
    const visible = items.filter(d => d.kind !== "unit");
    const maxNorm = Math.max(1, ...visible.map(d => d.norm));
    for (const d of visible) {
      const qScale = Math.sqrt(d.norm / maxNorm) * Math.max(0.08, rho);
      for (const f of d.fiber.slice(0, Math.min(state.fiberCount, 5))) {
        const pNorm = Math.sqrt(Math.max(0, f.pnorm));
        const baseAngle = Math.atan2(d.b, d.a || 1);
        const point = [
          qScale * Math.cos(baseAngle) * (0.70 + 0.04 * pNorm),
          qScale * Math.sin(baseAngle) * (0.70 + 0.04 * pNorm),
          qScale * Math.cos(baseAngle * 0.5 + f.pnorm),
          qScale * Math.sin(baseAngle * 0.5 + f.delta)
        ];
        const sliceCoord = dot4(point, axis);
        const tolerance = Math.max(0.045, rho * 0.12);
        if (Math.abs(sliceCoord - offset) <= tolerance) {
          const centered = subScale4(point, axis, sliceCoord);
          const x = dot4(centered, basis[0]);
          const y = dot4(centered, basis[1]);
          const z = dot4(centered, basis[2]);
          const rad = Math.max(1e-6, Math.sqrt(x * x + y * y + z * z));
          const scale = sliceRadius / Math.max(sliceRadius, rad);
          samples.push({d, p: {x: x * scale, y: y * scale, z: z * scale}, depth: z});
        }
      }
    }
    samples.sort((a, b) => a.depth - b.depth);
    return samples;
  }

  function collectSectionSamples(items, rho, gaussianCut, eulerCut, gaussianAxis, eulerAxis, basis, sectionRadius) {
    const samples = [];
    const visible = items.filter(d => d.kind !== "unit");
    const maxNorm = Math.max(1, ...visible.map(d => d.norm));
    const tolerance = Math.max(0.045, rho * 0.11);
    for (const d of visible) {
      const qScale = Math.sqrt(d.norm / maxNorm) * Math.max(0.08, rho);
      for (const f of d.fiber.slice(0, Math.min(state.fiberCount, 5))) {
        const pNorm = Math.sqrt(Math.max(0, f.pnorm));
        const baseAngle = Math.atan2(d.b, d.a || 1);
        const point = [
          qScale * Math.cos(baseAngle) * (0.70 + 0.04 * pNorm),
          qScale * Math.sin(baseAngle) * (0.70 + 0.04 * pNorm),
          qScale * Math.cos(baseAngle * 0.5 + f.pnorm),
          qScale * Math.sin(baseAngle * 0.5 + f.delta)
        ];
        const gCoord = dot4(point, gaussianAxis);
        const eCoord = dot4(point, eulerAxis);
        if (Math.abs(gCoord - gaussianCut) <= tolerance && Math.abs(eCoord - eulerCut) <= tolerance) {
          let centered = subScale4(point, gaussianAxis, gCoord);
          centered = subScale4(centered, eulerAxis, eCoord);
          const x = dot4(centered, basis[0]);
          const y = dot4(centered, basis[1]);
          const rad = Math.max(1e-6, Math.sqrt(x * x + y * y));
          const scale = sectionRadius / Math.max(sectionRadius, rad);
          samples.push({d, p: {x: x * scale, y: y * scale}, gCoord, eCoord});
        }
      }
    }
    return samples;
  }

  function drawSliceFrame(rect, title, subtitle) {
    const theta = state.thetaLevel;
    const rho = Math.sqrt(Math.max(0, 1 - Math.exp(-2 * theta / 3)));
    const offset = state.sliceOffset * rho;
    const sliceRadius = Math.sqrt(Math.max(0, rho * rho - offset * offset));
    const axis = axisVector();
    const basis = sliceBasis4(axis);
    panel(rect, title, subtitle);

    ctx.save();
    ctx.fillStyle = colors.muted;
    ctx.font = "11px ui-sans-serif, system-ui";
    ctx.fillText("rho = sqrt(1 - exp(-2 Theta / 3)) = " + rho.toFixed(3), rect.x + 12, rect.y + 55);
    ctx.fillText("slice offset = " + offset.toFixed(3) + ", shell radius = " + sliceRadius.toFixed(3), rect.x + 12, rect.y + 70);
    ctx.restore();

    const latSteps = 28;
    const lonSteps = 84;
    for (let i = 1; i < latSteps; i++) {
      const phi = Math.PI * i / latSteps;
      const r = sliceRadius * Math.sin(phi);
      const z = sliceRadius * Math.cos(phi);
      const pts = [];
      for (let j = 0; j <= lonSteps; j++) {
        const t = Math.PI * 2 * j / lonSteps;
        pts.push(project3({x: r * Math.cos(t), y: r * Math.sin(t), z}, rect));
      }
      ctx.save();
      ctx.strokeStyle = colors.green;
      ctx.globalAlpha = 0.12 + 0.32 * Math.sin(phi);
      ctx.lineWidth = 1.0;
      ctx.beginPath();
      pts.forEach((p, idx) => idx ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y));
      ctx.stroke();
      ctx.restore();
    }
    for (const z of [-sliceRadius, -sliceRadius * 0.5, 0, sliceRadius * 0.5, sliceRadius]) {
      drawCircle3(rect, sliceRadius, z, colors.node, Math.abs(z) < 1e-6 ? 0.70 : 0.22, Math.abs(z) > sliceRadius * 0.8);
    }

    return {rho, offset, sliceRadius, axis, basis};
  }

  function drawInvariantSlice(rect, items) {
    const frame = drawSliceFrame(
      rect,
      "4D invariant slice",
      "Theta level in R4=C2, cut by " + state.sliceAxis + "; rendered as a 3D shell"
    );
    const {rho, offset, axis, basis, sliceRadius} = frame;
    const near = collectSliceSamples(items, rho, offset, axis, basis, sliceRadius);
    for (const n of near) {
      const p = project3(n.p, rect);
      const r = dotRadius(near.length, n.d.prime, 4.2, 2.6);
      ctx.save();
      ctx.fillStyle = colorFor(n.d);
      ctx.globalAlpha = n.d.prime ? 0.94 : 0.36;
      ctx.strokeStyle = "#0f172a";
      ctx.lineWidth = n.d.prime ? 0.8 : 0;
      ctx.beginPath();
      ctx.arc(p.x, p.y, r, 0, Math.PI * 2);
      ctx.fill();
      if (n.d.prime) ctx.stroke();
      ctx.restore();
    }

    const axes = [
      {p: project3({x: sliceRadius, y: 0, z: 0}, rect), label: "e1"},
      {p: project3({x: 0, y: sliceRadius, z: 0}, rect), label: "e2"},
      {p: project3({x: 0, y: 0, z: sliceRadius}, rect), label: "e3"}
    ];
    const origin = project3({x: 0, y: 0, z: 0}, rect);
    ctx.save();
    ctx.strokeStyle = "rgba(15,23,42,0.35)";
    ctx.fillStyle = colors.ink;
    ctx.font = "700 10px ui-sans-serif, system-ui";
    for (const ax of axes) {
      ctx.beginPath(); ctx.moveTo(origin.x, origin.y); ctx.lineTo(ax.p.x, ax.p.y); ctx.stroke();
      ctx.fillText(ax.label, ax.p.x + 4, ax.p.y + 2);
    }
    ctx.restore();
  }

  function drawPrimeResidualSlice(rect, items) {
    const frame = drawSliceFrame(
      rect,
      "prime residual on 4D slice",
      "observed prime density minus expected all-node background"
    );
    const {rho, offset, axis, basis, sliceRadius} = frame;
    const samples = collectSliceSamples(items, rho, offset, axis, basis, sliceRadius);
    const thetaBins = 12;
    const phiBins = 24;
    const bins = Array.from({length: thetaBins * phiBins}, () => ({
      all: 0,
      prime: 0,
      theta: 0,
      phi: 0
    }));
    let totalAll = 0;
    let totalPrime = 0;
    for (const s of samples) {
      const r = Math.max(1e-9, Math.sqrt(s.p.x * s.p.x + s.p.y * s.p.y + s.p.z * s.p.z));
      const theta = Math.acos(Math.max(-1, Math.min(1, s.p.z / r)));
      const phi = (Math.atan2(s.p.y, s.p.x) + Math.PI * 2) % (Math.PI * 2);
      const ti = Math.min(thetaBins - 1, Math.floor(theta / Math.PI * thetaBins));
      const pi = Math.min(phiBins - 1, Math.floor(phi / (Math.PI * 2) * phiBins));
      const idx = ti * phiBins + pi;
      bins[idx].all += 1;
      bins[idx].prime += s.d.prime ? 1 : 0;
      bins[idx].theta = (ti + 0.5) * Math.PI / thetaBins;
      bins[idx].phi = (pi + 0.5) * Math.PI * 2 / phiBins;
      totalAll += 1;
      totalPrime += s.d.prime ? 1 : 0;
    }

    const primeRate = totalAll ? totalPrime / totalAll : 0;
    let maxScore = 1;
    for (const b of bins) {
      if (!b.all) continue;
      const expected = primeRate * b.all;
      b.score = (b.prime - expected) / Math.sqrt(expected + 1);
      maxScore = Math.max(maxScore, Math.abs(b.score));
    }

    const rendered = bins
      .filter(b => b.all > 0)
      .map(b => {
        const r = sliceRadius;
        const sinT = Math.sin(b.theta);
        return {
          b,
          p: {
            x: r * sinT * Math.cos(b.phi),
            y: r * sinT * Math.sin(b.phi),
            z: r * Math.cos(b.theta)
          }
        };
      })
      .sort((a, b) => a.p.z - b.p.z);

    for (const cell of rendered) {
      const score = cell.b.score || 0;
      const p = project3(cell.p, rect);
      const mag = Math.min(1, Math.abs(score) / maxScore);
      ctx.save();
      ctx.globalAlpha = 0.18 + 0.62 * mag;
      ctx.fillStyle = score >= 0 ? colors.surplus : colors.deficit;
      ctx.strokeStyle = "rgba(15,23,42,0.22)";
      ctx.lineWidth = 0.7;
      ctx.beginPath();
      ctx.arc(p.x, p.y, 3.5 + 7.5 * mag, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();
      ctx.restore();
    }

    const strongest = rendered
      .slice()
      .sort((a, b) => Math.abs(b.b.score || 0) - Math.abs(a.b.score || 0))
      .slice(0, 3);
    ctx.save();
    ctx.font = "11px ui-sans-serif, system-ui";
    ctx.fillStyle = colors.muted;
    ctx.fillText("samples = " + totalAll + ", prime rate = " + (primeRate * 100).toFixed(1) + "%", rect.x + 12, rect.y + 86);
    ctx.fillStyle = colors.surplus;
    ctx.fillText("red: prime surplus", rect.x + 12, rect.y + rect.h - 38);
    ctx.fillStyle = colors.deficit;
    ctx.fillText("blue: prime deficit", rect.x + 12, rect.y + rect.h - 22);
    ctx.fillStyle = colors.muted;
    strongest.forEach((s, i) => {
      const sign = (s.b.score || 0) >= 0 ? "+" : "";
      ctx.fillText(
        sign + (s.b.score || 0).toFixed(2) + " (" + s.b.prime + "/" + s.b.all + ")",
        rect.x + rect.w - 98,
        rect.y + rect.h - 38 + i * 13
      );
    });
    ctx.restore();
  }

  function drawGECut(rect, items) {
    const theta = state.thetaLevel;
    const rho = Math.sqrt(Math.max(0, 1 - Math.exp(-2 * theta / 3)));
    const gaussianAxis = gaussianVector();
    const eulerAxis = eulerVector(gaussianAxis);
    const gaussianCut = state.sliceOffset * rho;
    const eulerCut = state.eulerCut * rho;
    const sectionRadius = Math.sqrt(Math.max(0, rho * rho - gaussianCut * gaussianCut - eulerCut * eulerCut));
    const basis = sectionBasis4(gaussianAxis, eulerAxis);
    panel(
      rect,
      "Gaussian/Euler two-cut",
      "Theta level in R4=C2 cut by Gaussian denominator and Euler/gap axes"
    );

    const cx = rect.x + rect.w * 0.50;
    const cy = rect.y + rect.h * 0.58;
    const scale = Math.min(rect.w, rect.h) * 0.38 / Math.max(0.1, rho);
    const toXY = p => ({x: cx + p.x * scale, y: cy - p.y * scale});
    const samples = collectSectionSamples(items, rho, gaussianCut, eulerCut, gaussianAxis, eulerAxis, basis, sectionRadius);

    ctx.save();
    ctx.fillStyle = colors.muted;
    ctx.font = "11px ui-sans-serif, system-ui";
    ctx.fillText("Theta rho = " + rho.toFixed(3), rect.x + 12, rect.y + 55);
    ctx.fillText("Gaussian cut = " + gaussianCut.toFixed(3) + ", Euler/gap cut = " + eulerCut.toFixed(3), rect.x + 12, rect.y + 70);
    ctx.fillText("2D section radius = " + sectionRadius.toFixed(3) + ", samples = " + samples.length, rect.x + 12, rect.y + 85);
    ctx.restore();

    ctx.save();
    ctx.strokeStyle = "#d8dee9";
    ctx.lineWidth = 1;
    for (let i = -4; i <= 4; i++) {
      const v = i / 4 * sectionRadius;
      let a = toXY({x: -sectionRadius, y: v});
      let b = toXY({x: sectionRadius, y: v});
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
      a = toXY({x: v, y: -sectionRadius});
      b = toXY({x: v, y: sectionRadius});
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
    }
    ctx.strokeStyle = colors.green;
    ctx.lineWidth = 1.4;
    ctx.beginPath();
    ctx.arc(cx, cy, sectionRadius * scale, 0, Math.PI * 2);
    ctx.stroke();
    ctx.strokeStyle = "rgba(15,23,42,0.35)";
    ctx.beginPath(); ctx.moveTo(cx - sectionRadius * scale, cy); ctx.lineTo(cx + sectionRadius * scale, cy); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(cx, cy - sectionRadius * scale); ctx.lineTo(cx, cy + sectionRadius * scale); ctx.stroke();
    ctx.fillStyle = colors.ink;
    ctx.font = "700 10px ui-sans-serif, system-ui";
    ctx.fillText("Gaussian residual coordinate", cx - 78, cy + sectionRadius * scale + 18);
    ctx.save();
    ctx.translate(cx - sectionRadius * scale - 24, cy + 62);
    ctx.rotate(-Math.PI / 2);
    ctx.fillText("Euler/gap residual coordinate", 0, 0);
    ctx.restore();
    ctx.restore();

    for (const s of samples) {
      const p = toXY(s.p);
      const r = dotRadius(samples.length, s.d.prime, 4.5, 2.7);
      ctx.save();
      ctx.fillStyle = colorFor(s.d);
      ctx.globalAlpha = s.d.prime ? 0.94 : 0.32;
      ctx.strokeStyle = "#0f172a";
      ctx.lineWidth = s.d.prime ? 0.8 : 0;
      ctx.beginPath();
      ctx.arc(p.x, p.y, r, 0, Math.PI * 2);
      ctx.fill();
      if (s.d.prime) ctx.stroke();
      ctx.restore();
    }
  }

  function collectGECloudSamples(items) {
    const samples = [];
    const visible = items.filter(d => d.kind !== "unit");
    const maxNorm = Math.max(1, ...visible.map(d => d.norm));
    const gaussianAxis = gaussianVector();
    const eulerAxis = eulerVector(gaussianAxis);
    for (const d of visible) {
      const qScale = Math.sqrt(d.norm / maxNorm);
      for (const f of d.fiber.slice(0, Math.min(state.fiberCount, 5))) {
        const pNorm = Math.sqrt(Math.max(0, f.pnorm));
        const baseAngle = Math.atan2(d.b, d.a || 1);
        const point = [
          qScale * Math.cos(baseAngle) * (0.70 + 0.04 * pNorm),
          qScale * Math.sin(baseAngle) * (0.70 + 0.04 * pNorm),
          qScale * Math.cos(baseAngle * 0.5 + f.pnorm),
          qScale * Math.sin(baseAngle * 0.5 + f.delta)
        ];
        samples.push({
          d,
          f,
          p: {
            x: dot4(point, gaussianAxis),
            y: dot4(point, eulerAxis),
            n: d.norm
          }
        });
      }
    }
    return samples;
  }

  function sampleKey(s) {
    return s.d.id + "|" + s.f.p + "|" + s.f.delta;
  }

  function formatCoord(x) {
    return (Math.round(x * 1000) / 1000).toFixed(3);
  }

  function familyKey(D, S) {
    return D + "," + S;
  }

  const ODD_SPLIT_RADII = [1, 3, 5, 7, 9, 11];
  const LIFTED_PAIR_VECTORS = [
    {name: "4x2+", dx: 4, dy: 2},
    {name: "4x2-", dx: 4, dy: -2},
    {name: "2x4+", dx: 2, dy: 4},
    {name: "2x4-", dx: 2, dy: -4},
    {name: "6x2+", dx: 6, dy: 2},
    {name: "6x2-", dx: 6, dy: -2},
    {name: "2x6+", dx: 2, dy: 6},
    {name: "2x6-", dx: 2, dy: -6}
  ];
  const COMPACT_CELL_RADIUS = 11;
  const FAMILY_DIRECTIONS = [
    {name: "h", dx: 1, dy: 0},
    {name: "v", dx: 0, dy: 1},
    {name: "d+", dx: 1, dy: 1},
    {name: "d-", dx: 1, dy: -1}
  ];

  function isPrimeBearingFamilyCoord(D, S) {
    return (Math.abs(D % 2) === 1 && Math.abs(S % 2) === 1) || (D === 0 && S === 2);
  }

  function oddSplitVectors(radius) {
    const step = 2 * radius;
    return FAMILY_DIRECTIONS.map(dir => ({
      name: dir.name,
      dx: dir.dx * step,
      dy: dir.dy * step
    }));
  }

  function fieldCycleVectors() {
    const seen = new Set();
    const vectors = [];
    const add = (dx, dy, name) => {
      if (dx === 0 && dy === 0) return;
      const key = dx + "," + dy;
      if (seen.has(key)) return;
      seen.add(key);
      vectors.push({dx, dy, name});
    };
    for (const radius of ODD_SPLIT_RADII) {
      for (const vec of oddSplitVectors(radius)) add(vec.dx, vec.dy, "rho" + radius + ":" + vec.name);
    }
    for (const vec of LIFTED_PAIR_VECTORS) add(vec.dx, vec.dy, "lift:" + vec.name);
    return vectors;
  }

  function supportStepVectors() {
    const seen = new Set();
    const vectors = [];
    const add = (dx, dy, name) => {
      if (dx === 0 && dy === 0) return;
      const key = dx + "," + dy;
      if (seen.has(key)) return;
      seen.add(key);
      vectors.push({dx, dy, name});
    };
    const addSigned = (dx, dy, name) => {
      add(dx, dy, name + "+");
      add(-dx, -dy, name + "-");
    };
    for (const radius of ODD_SPLIT_RADII) {
      for (const vec of oddSplitVectors(radius)) addSigned(vec.dx, vec.dy, "rho" + radius + ":" + vec.name);
    }
    for (const vec of LIFTED_PAIR_VECTORS) addSigned(vec.dx, vec.dy, "lift:" + vec.name);
    return vectors;
  }

  function classifierLabel(info) {
    if (!info) return "none";
    const kinds = Array.from(info.kinds || []).slice(0, 3).join(", ");
    return "R=" + info.radius + (kinds ? " (" + kinds + ")" : "");
  }

  function detectFamilyMotifs(pts) {
    const atoms = pts.filter(item => item.d.prime);
    const byField = new Map(atoms.map(item => [familyKey(item.D, item.S), item]));
    const step = 2;
    const squares = [];
    const runs3 = [];
    const runs4 = [];
    const splitPairs = [];
    const nearestRadius = new Map();
    const markRadius = (item, radius, kind) => {
      const old = nearestRadius.get(item.d.id);
      if (!old || radius < old.radius) {
        nearestRadius.set(item.d.id, {radius, kinds: new Set([kind])});
      } else if (radius === old.radius) {
        old.kinds.add(kind);
      }
    };
    for (const item of atoms) {
      const D = item.D;
      const S = item.S;
      const at = (x, y) => byField.get(familyKey(x, y));
      const square = [
        item,
        at(D + step, S),
        at(D, S + step),
        at(D + step, S + step)
      ];
      if (square.every(Boolean)) {
        squares.push(square);
        for (const corner of square) markRadius(corner, 1, "square");
      }
      for (const dir of FAMILY_DIRECTIONS) {
        const h3 = [item, at(D + step * dir.dx, S + step * dir.dy), at(D + 2 * step * dir.dx, S + 2 * step * dir.dy)];
        if (h3.every(Boolean)) {
          runs3.push(h3);
          for (const corner of h3) markRadius(corner, 1, dir.name + "3");
        }
        const h4 = [item, at(D + step * dir.dx, S + step * dir.dy), at(D + 2 * step * dir.dx, S + 2 * step * dir.dy), at(D + 3 * step * dir.dx, S + 3 * step * dir.dy)];
        if (h4.every(Boolean)) {
          runs4.push(h4);
          for (const corner of h4) markRadius(corner, 1, dir.name + "4");
        }
      }
      for (const radius of ODD_SPLIT_RADII) {
        for (const vec of oddSplitVectors(radius)) {
          const other = at(D + vec.dx, S + vec.dy);
          if (!other) continue;
          const kind = "rho" + radius + ":" + vec.name;
          markRadius(item, radius, kind);
          markRadius(other, radius, kind);
          if (radius > 1) splitPairs.push({items: [item, other], radius, dir: vec.name});
        }
      }
      for (const vec of LIFTED_PAIR_VECTORS) {
        const other = at(D + vec.dx, S + vec.dy);
        if (!other) continue;
        const radius = Math.max(Math.abs(vec.dx), Math.abs(vec.dy)) / 2;
        const kind = "lift:" + vec.name;
        markRadius(item, radius, kind);
        markRadius(other, radius, kind);
        splitPairs.push({items: [item, other], radius, dir: kind});
      }
    }
    for (const item of atoms) {
      let found = false;
      for (let radius = 1; radius <= COMPACT_CELL_RADIUS && !found; radius++) {
        for (let u = -radius; u <= radius && !found; u++) {
          for (let v = -radius; v <= radius; v++) {
            if (u === 0 && v === 0) continue;
            if (Math.max(Math.abs(u), Math.abs(v)) !== radius) continue;
            const other = byField.get(familyKey(item.D + 2 * u, item.S + 2 * v));
            if (!other) continue;
            markRadius(item, radius, "cell");
            found = true;
            break;
          }
        }
      }
    }
    const cellCoveredAtoms = atoms.filter(item => nearestRadius.has(item.d.id)).length;
    const uncoveredAtoms = atoms.filter(item => !nearestRadius.has(item.d.id)).length;
    return {squares, runs3, runs4, splitPairs, nearestRadius, cellCoveredAtoms, uncoveredAtoms};
  }

  function detectFamilyCycles(pts) {
    const targetId = state.hoverSample?.family ? state.hoverSample.d.id : null;
    const fallback = pts.find(item => item.d.prime && item.d.kind !== "unit") || pts.find(item => item.d.prime);
    const target = (targetId && pts.find(item => item.d.id === targetId)) || fallback;
    if (!target || !isPrimeBearingFamilyCoord(target.D, target.S)) {
      return {cycles: [], covered: new Map(), target: null, counts: {cycles: 0, coveredAtoms: 0, area: 0, meanArea: 0, supportKinds: 0}};
    }
    const byField = new Map(pts.map(item => [familyKey(item.D, item.S), item]));
    const edges = new Map();
    const adjacency = new Map();
    const cycles = [];
    const seen = new Set();
    const covered = new Map();
    let totalArea = 0;
    const supportKinds = new Set();
    const maxCycles = 80;
    const maxDepth = 8;
    const minReturnRadius = 4;
    const maxBranches = 7;

    const mark = (item, area) => {
      const old = covered.get(item.d.id) || 0;
      covered.set(item.d.id, old + area);
    };
    const nodeKey = item => familyKey(item.D, item.S);
    const targetKey = nodeKey(target);
    const compatible = item => item && (item.d.prime || item.d.id === target.d.id);
    const edgeKey = (a, b) => {
      const ka = nodeKey(a);
      const kb = nodeKey(b);
      return ka < kb ? ka + "|" + kb : kb + "|" + ka;
    };
    const addAdj = (a, b, kind) => {
      const key = nodeKey(a);
      const list = adjacency.get(key) || [];
      if (!list.some(edge => edge.item === b)) list.push({item: b, kind});
      adjacency.set(key, list);
    };
    const addEdge = (a, b, kind) => {
      if (!a || !b || a === b) return;
      const key = edgeKey(a, b);
      const edge = edges.get(key) || {a, b, kinds: new Set()};
      edge.kinds.add(kind);
      edges.set(key, edge);
      addAdj(a, b, kind);
      addAdj(b, a, kind);
      supportKinds.add(kind);
    };
    const getEdge = (a, b) => edges.get(edgeKey(a, b));
    const addSupportedMotif = (kind, coords, options = {}) => {
      const items = coords.map(([D, S]) => byField.get(familyKey(D, S)));
      if (!items.every(compatible)) return;
      const loop = options.loop || false;
      for (let i = 0; i + 1 < items.length; i++) addEdge(items[i], items[i + 1], kind);
      if (loop && items.length > 2) addEdge(items[items.length - 1], items[0], kind);
    };
    const distFromTarget = item => Math.hypot(item.D - target.D, item.S - target.S);
    const unitDot = (a, b) => {
      const la = Math.hypot(a.dx, a.dy);
      const lb = Math.hypot(b.dx, b.dy);
      if (!la || !lb) return 0;
      return (a.dx * b.dx + a.dy * b.dy) / (la * lb);
    };
    const polygonArea = items => {
      let s = 0;
      for (let i = 0; i < items.length; i++) {
        const p = items[i];
        const q = items[(i + 1) % items.length];
        s += p.D * q.S - q.D * p.S;
      }
      return Math.abs(s) / 8;
    };
    const addCycle = (items, forcedKinds = []) => {
      if (cycles.length >= maxCycles) return;
      const unique = new Set(items.map(nodeKey));
      if (unique.size !== items.length) return;
      const area = polygonArea(items);
      if (area <= 0) return;
      const id = Array.from(unique).sort().join("|");
      if (seen.has(id)) return;
      const kinds = new Set(forcedKinds);
      for (let i = 0; i < items.length; i++) {
        const edge = getEdge(items[i], items[(i + 1) % items.length]);
        if (!edge && !forcedKinds.length) return;
        if (edge) for (const kind of edge.kinds) kinds.add(kind);
      }
      seen.add(id);
      const cycle = {items, area, families: Array.from(kinds).sort()};
      cycles.push(cycle);
      totalArea += area;
      for (const p of items) mark(p, area);
    };

    for (const item of pts) {
      if (!isPrimeBearingFamilyCoord(item.D, item.S) || !compatible(item)) continue;
      const D = item.D;
      const S = item.S;
      addSupportedMotif("square", [[D, S], [D + 2, S], [D + 2, S + 2], [D, S + 2]], {loop: true});
      for (const dir of FAMILY_DIRECTIONS) {
        for (const length of [3, 4]) {
          const coords = [];
          for (let i = 0; i < length; i++) coords.push([D + 2 * i * dir.dx, S + 2 * i * dir.dy]);
          addSupportedMotif(dir.name + length, coords);
        }
      }
      for (const radius of ODD_SPLIT_RADII) {
        for (const vec of oddSplitVectors(radius)) {
          addSupportedMotif("rho" + radius + ":" + vec.name, [[D, S], [D + vec.dx, S + vec.dy]]);
        }
      }
      for (const vec of LIFTED_PAIR_VECTORS) {
        addSupportedMotif("lift:" + vec.name, [[D, S], [D + vec.dx, S + vec.dy]]);
      }
    }

    const sortEdges = (current, path, maxRadius) => {
      const prev = path.length > 1 ? path[path.length - 2] : null;
      const heading = prev ? {dx: current.D - prev.D, dy: current.S - prev.S} : null;
      const readyToReturn = path.length >= 4 && maxRadius >= minReturnRadius;
      const pathIndex = new Map(path.map((item, i) => [nodeKey(item), i]));
      const d0 = distFromTarget(current);
      return (adjacency.get(nodeKey(current)) || [])
        .slice()
        .sort((a, b) => {
          const score = edge => {
            const next = edge.item;
            const nextKey = nodeKey(next);
            const step = {dx: next.D - current.D, dy: next.S - current.S};
            const d1 = distFromTarget(next);
            const turn = heading ? 1 - unitDot(heading, step) : 0;
            const closeIndex = pathIndex.has(nextKey) ? pathIndex.get(nextKey) : -1;
            const canClose = closeIndex >= 0 && closeIndex <= path.length - 3 && readyToReturn;
            if (canClose) {
              const home = {dx: next.D - current.D, dy: next.S - current.S};
              return -1200 - 10 * (path.length - closeIndex) - 2.4 * unitDot(step, home);
            }
            if (closeIndex >= 0) return 1000;
            if (readyToReturn) {
              const home = {dx: target.D - current.D, dy: target.S - current.S};
              return (d1 - d0) - 2.4 * unitDot(step, home) + 0.35 * turn;
            }
            return -(d1 - d0) + 0.45 * turn;
          };
          return score(a) - score(b);
        });
    };
    const dfs = (path, used, kinds, maxRadius) => {
      if (cycles.length >= maxCycles) return;
      const current = path[path.length - 1];
      const readyToReturn = path.length >= 4 && maxRadius >= minReturnRadius;
      const options = sortEdges(current, path, maxRadius).slice(0, maxBranches);
      for (const edge of options) {
        if (cycles.length >= maxCycles) break;
        const next = edge.item;
        const key = nodeKey(next);
        const nextKinds = kinds.concat(edge.kind);
        if (used.has(key)) {
          const closeIndex = path.findIndex(item => nodeKey(item) === key);
          const loop = closeIndex >= 0 ? path.slice(closeIndex) : [];
          if (readyToReturn && closeIndex <= path.length - 3 && loop.length >= 3) addCycle(loop, nextKinds);
          continue;
        }
        if (path.length >= maxDepth) continue;
        const nextRadius = Math.max(maxRadius, distFromTarget(next));
        used.add(key);
        path.push(next);
        dfs(path, used, nextKinds, nextRadius);
        path.pop();
        used.delete(key);
      }
    };
    const used = new Set([targetKey]);
    dfs([target], used, [], 0);

    const coveredAtoms = covered.size;
    const meanArea = coveredAtoms ? totalArea / coveredAtoms : 0;
    return {cycles, covered, target, counts: {cycles: cycles.length, coveredAtoms, area: totalArea, meanArea, supportKinds: supportKinds.size}};
  }

  function drawFamilyCycles(rect, cycles) {
    const projected = item => project3(item.p, rect);
    const visibleCycles = cycles.cycles
      .slice()
      .sort((a, b) => a.area - b.area)
      .slice(-900);
    const maxArea = Math.max(1, ...visibleCycles.map(c => c.area));
    ctx.save();
    for (const cycle of visibleCycles) {
      const pts = cycle.items.map(projected);
      const alpha = 0.035 + 0.16 * Math.min(1, cycle.area / maxArea);
      ctx.globalAlpha = alpha;
      ctx.fillStyle = colors.cycleFill;
      ctx.strokeStyle = colors.cycleStroke;
      ctx.lineWidth = 0.65 + 1.1 * Math.min(1, cycle.area / maxArea);
      ctx.beginPath();
      pts.forEach((p, i) => {
        if (i === 0) ctx.moveTo(p.x, p.y);
        else ctx.lineTo(p.x, p.y);
      });
      ctx.closePath();
      ctx.fill();
      ctx.globalAlpha = Math.min(0.52, alpha + 0.18);
      ctx.stroke();
    }
    ctx.restore();
    if (cycles.target) {
      const p = projected(cycles.target);
      ctx.save();
      ctx.strokeStyle = colors.cycleStroke;
      ctx.lineWidth = 2.2;
      ctx.globalAlpha = 0.9;
      ctx.beginPath();
      ctx.arc(p.x, p.y, 11, 0, Math.PI * 2);
      ctx.stroke();
      ctx.fillStyle = colors.cycleStroke;
      ctx.font = "800 10px ui-sans-serif, system-ui";
      ctx.fillText("cycle target", p.x + 13, p.y - 8);
      ctx.restore();
    }
  }

  function drawFamilyMotifs(rect, motifs) {
    const projected = item => project3(item.p, rect);
    const drawRun = (run, color, width, alpha) => {
      ctx.save();
      ctx.strokeStyle = color;
      ctx.lineWidth = width;
      ctx.globalAlpha = alpha;
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      ctx.beginPath();
      run.forEach((item, i) => {
        const p = projected(item);
        if (i === 0) ctx.moveTo(p.x, p.y);
        else ctx.lineTo(p.x, p.y);
      });
      ctx.stroke();
      ctx.restore();
    };
    if (motifs.splitPairs.length && state.zoom > 0.42) {
      const alpha = Math.max(0.035, 0.13 * densityScale(motifs.splitPairs.length));
      for (const pair of motifs.splitPairs) {
        drawRun(pair.items, colors.motifSplit, pair.radius === 3 ? 0.8 : 0.55, alpha);
      }
    }
    ctx.save();
    ctx.fillStyle = colors.motifSquare;
    ctx.strokeStyle = colors.motifSquare;
    ctx.lineWidth = 1.2;
    for (const square of motifs.squares) {
      const p0 = projected(square[0]);
      const p1 = projected(square[1]);
      const p3 = projected(square[3]);
      const p2 = projected(square[2]);
      ctx.globalAlpha = 0.10;
      ctx.beginPath();
      ctx.moveTo(p0.x, p0.y);
      ctx.lineTo(p1.x, p1.y);
      ctx.lineTo(p3.x, p3.y);
      ctx.lineTo(p2.x, p2.y);
      ctx.closePath();
      ctx.fill();
      ctx.globalAlpha = 0.34;
      ctx.stroke();
    }
    ctx.restore();
    for (const run of motifs.runs3) drawRun(run, colors.motifRun3, 1.45, 0.30);
    for (const run of motifs.runs4) drawRun(run, colors.motifRun4, 2.15, 0.42);
  }

  function posMod(n, m) {
    return ((n % m) + m) % m;
  }

  function leastDivisor(n) {
    if (n % 2 === 0) return 2;
    for (let p = 3; p * p <= n; p += 2) {
      if (n % p === 0) return p;
    }
    return n;
  }

  function gcdInt(a, b) {
    a = Math.abs(a);
    b = Math.abs(b);
    while (b) {
      const t = a % b;
      a = b;
      b = t;
    }
    return a;
  }

  function obstructionForNorm(n) {
    const p = leastDivisor(n);
    if (p === 2) return {p, kind: "ramified", color: colors.ramified};
    if (p % 4 === 3) return {p, kind: "inert", color: colors.inert};
    if (p % 4 === 1) return {p, kind: "split", color: colors.split};
    return {p, kind: "composite", color: colors.composite};
  }

  function obstructionFor(d) {
    return obstructionForNorm(d.norm);
  }

  function collectFamilyDefects(pts) {
    const byField = new Map(pts.map(item => [familyKey(item.D, item.S), item]));
    const atomsByField = new Map(pts.filter(item => item.d.prime).map(item => [familyKey(item.D, item.S), item]));
    const classifierItems = pts.filter(item => isPrimeBearingFamilyCoord(item.D, item.S));
    const maxAbs = Math.max(1, ...pts.map(item => Math.max(Math.abs(item.D), Math.abs(item.S))));
    const minS = Math.min(...pts.map(item => item.S));
    const maxS = Math.max(...pts.map(item => item.S));
    const minD = Math.min(...pts.map(item => item.D));
    const maxD = Math.max(...pts.map(item => item.D));
    const candidates = [];
    const failures = new Map();
    const classifiers = new Map();
    const at = (D, S) => byField.get(familyKey(D, S));
    const addClassification = (item, candidate) => {
      const radius = candidate.radius || 0;
      const old = classifiers.get(item.d.id);
      if (!old || radius < old.radius) {
        classifiers.set(item.d.id, {radius, kinds: new Set([candidate.kind])});
      } else if (radius === old.radius) {
        old.kinds.add(candidate.kind);
      }
    };
    const addCandidate = (kind, coords, options = {}) => {
      const corners = coords.map(([D, S]) => at(D, S));
      if (!corners.every(Boolean)) return;
      const failed = corners.filter(item => !item.d.prime);
      if (!failed.length) return;
      const candidate = {
        kind,
        corners,
        failed,
        radius: options.radius || 0,
        draw: options.draw !== false
      };
      candidates.push(candidate);
      for (const item of failed) {
        failures.set(item.d.id, item);
        addClassification(item, candidate);
      }
    };
    for (let U = Math.floor((minD - 1) / 10) * 10; U <= maxD + 1; U += 10) {
      for (let V = Math.floor((minS - 1) / 10) * 10; V <= maxS + 1; V += 10) {
        addCandidate("square", [[U - 1, V - 1], [U + 1, V - 1], [U + 1, V + 1], [U - 1, V + 1]], {radius: 1});
      }
    }
    for (let C = Math.floor((minD - 3) / 10) * 10; C <= maxD + 3; C += 10) {
      for (let S = minS; S <= maxS; S++) {
        if (posMod(S, 10) !== 5) continue;
        addCandidate("h4", [[C - 3, S], [C - 1, S], [C + 1, S], [C + 3, S]], {radius: 1});
      }
    }
    for (let D = minD; D <= maxD; D++) {
      if (posMod(D, 10) !== 5) continue;
      for (let C = Math.floor((minS - 3) / 10) * 10; C <= maxS + 3; C += 10) {
        addCandidate("v4", [[D, C - 3], [D, C - 1], [D, C + 1], [D, C + 3]], {radius: 1});
      }
    }
    for (const item of classifierItems) {
      const D = item.D;
      const S = item.S;
      addCandidate("sq2", [[D, S], [D + 2, S], [D, S + 2], [D + 2, S + 2]], {radius: 1, draw: false});
      for (const dir of FAMILY_DIRECTIONS) {
        for (const length of [3, 4]) {
          const coords = [];
          for (let i = 0; i < length; i++) {
            coords.push([D + 2 * i * dir.dx, S + 2 * i * dir.dy]);
          }
          addCandidate(dir.name + length, coords, {radius: 1, draw: false});
        }
      }
    }
    for (const item of classifierItems) {
      for (const radius of ODD_SPLIT_RADII) {
        for (const vec of oddSplitVectors(radius)) {
          const D = item.D + vec.dx;
          const S = item.S + vec.dy;
          if (!isPrimeBearingFamilyCoord(D, S)) continue;
          addCandidate("rho" + radius + ":" + vec.name, [[item.D, item.S], [D, S]], {
            radius,
            draw: false
          });
        }
      }
      for (const vec of LIFTED_PAIR_VECTORS) {
        const D = item.D + vec.dx;
        const S = item.S + vec.dy;
        if (!isPrimeBearingFamilyCoord(D, S)) continue;
        addCandidate("lift:" + vec.name, [[item.D, item.S], [D, S]], {
          radius: Math.max(Math.abs(vec.dx), Math.abs(vec.dy)) / 2,
          draw: false
        });
      }
    }
    for (const item of classifierItems) {
      if (item.d.prime) continue;
      let found = false;
      for (let radius = 1; radius <= COMPACT_CELL_RADIUS && !found; radius++) {
        for (let u = -radius; u <= radius && !found; u++) {
          for (let v = -radius; v <= radius; v++) {
            if (u === 0 && v === 0) continue;
            if (Math.max(Math.abs(u), Math.abs(v)) !== radius) continue;
            const other = atomsByField.get(familyKey(item.D + 2 * u, item.S + 2 * v));
            if (!other) continue;
            failures.set(item.d.id, item);
            addClassification(item, {
              kind: "cell",
              radius,
              corners: [item, other],
              failed: [item],
              draw: false
            });
            found = true;
            break;
          }
        }
      }
    }
    const walls = [];
    const proposals = new Map();
    const addProposal = (item, g) => {
      const old = proposals.get(item.d.id) || new Set();
      old.add(g);
      proposals.set(item.d.id, old);
    };
    for (const candidate of candidates) {
      for (let i = 0; i < candidate.failed.length; i++) {
        for (let j = i + 1; j < candidate.failed.length; j++) {
          const a = candidate.failed[i];
          const b = candidate.failed[j];
          const g = gcdInt(a.d.norm, b.d.norm);
          if (g > 1 && g < Math.min(a.d.norm, b.d.norm)) {
            walls.push({candidate, a, b, g, obstruction: obstructionForNorm(g)});
            addProposal(a, g);
            addProposal(b, g);
          }
        }
      }
    }
    const compactProposals = new Map();
    for (const [id, factors] of proposals.entries()) {
      compactProposals.set(id, Array.from(factors).sort((a, b) => a - b));
    }
    const counts = {
      candidates: candidates.length,
      pairCandidates: candidates.filter(candidate => !candidate.draw).length,
      failedCorners: failures.size,
      classifiedCorners: classifiers.size,
      split: 0,
      inert: 0,
      ramified: 0,
      walls: walls.length,
      walledCorners: compactProposals.size
    };
    for (const item of failures.values()) {
      const obstruction = obstructionFor(item.d);
      if (obstruction.kind in counts) counts[obstruction.kind] += 1;
    }
    const compactClassifiers = new Map();
    for (const [id, info] of classifiers.entries()) {
      compactClassifiers.set(id, {
        radius: info.radius,
        kinds: Array.from(info.kinds).sort()
      });
    }
    return {candidates, failures: Array.from(failures.values()), counts, walls, proposals: compactProposals, classifiers: compactClassifiers, maxAbs};
  }

  function drawFamilyDefectSkeleton(rect, defects) {
    ctx.save();
    ctx.strokeStyle = "rgba(15,23,42,0.13)";
    ctx.lineWidth = 0.9;
    ctx.setLineDash([3, 4]);
    for (const candidate of defects.candidates) {
      if (!candidate.draw) continue;
      ctx.beginPath();
      candidate.corners.forEach((item, i) => {
        const p = project3(item.p, rect);
        if (i === 0) ctx.moveTo(p.x, p.y);
        else ctx.lineTo(p.x, p.y);
      });
      if (candidate.kind === "square") ctx.closePath();
      ctx.stroke();
    }
    ctx.restore();
  }

  function drawFamilyWalls(rect, defects) {
    const maxDrawnWalls = 3200;
    const stride = Math.max(1, Math.ceil(defects.walls.length / maxDrawnWalls));
    const drawnWalls = stride === 1
      ? defects.walls
      : defects.walls.filter((_, index) => index % stride === 0);
    const labelWalls = defects.walls.length <= 260 && state.zoom > 0.65;
    for (const wall of drawnWalls) {
      const a = project3(wall.a.p, rect);
      const b = project3(wall.b.p, rect);
      const mx = (a.x + b.x) / 2;
      const my = (a.y + b.y) / 2;
      ctx.save();
      ctx.strokeStyle = wall.obstruction.color;
      ctx.globalAlpha = 0.58;
      ctx.lineWidth = Math.max(1.0, 2.2 * densityScale(drawnWalls.length));
      ctx.lineCap = "round";
      ctx.beginPath();
      ctx.moveTo(a.x, a.y);
      ctx.lineTo(b.x, b.y);
      ctx.stroke();
      if (labelWalls) {
        ctx.globalAlpha = 0.95;
        ctx.fillStyle = "rgba(255,255,255,0.90)";
        ctx.strokeStyle = "rgba(15,23,42,0.16)";
        const label = "g=" + wall.g;
        ctx.font = "800 9px ui-sans-serif, system-ui";
        const w = ctx.measureText(label).width + 8;
        roundRect(mx - w / 2, my - 8, w, 15, 5);
        ctx.fill();
        ctx.stroke();
        ctx.fillStyle = wall.obstruction.color;
        ctx.fillText(label, mx - w / 2 + 4, my + 3);
      }
      ctx.restore();
    }
  }

  function drawFamilyDefectMarkers(rect, defects) {
    const failures = defects.failures;
    const labelFailures = failures.length <= 180;
    for (const item of failures) {
      const p = project3(item.p, rect);
      const obstruction = obstructionFor(item.d);
      const wallFactors = defects.proposals.get(item.d.id);
      const radius = Math.max(4.2, 7.0 * densityScale(failures.length));
      ctx.save();
      ctx.fillStyle = "rgba(255,255,255,0.84)";
      ctx.strokeStyle = wallFactors ? colors.node : obstruction.color;
      ctx.lineWidth = wallFactors ? 2.6 : 1.9;
      ctx.beginPath();
      ctx.arc(p.x, p.y, radius, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();
      ctx.fillStyle = obstruction.color;
      ctx.globalAlpha = 0.88;
      ctx.beginPath();
      ctx.arc(p.x, p.y, Math.max(1.7, radius * 0.34), 0, Math.PI * 2);
      ctx.fill();
      if (labelFailures && state.zoom > 0.75) {
        ctx.globalAlpha = 0.92;
        ctx.font = "800 8px ui-sans-serif, system-ui";
        ctx.fillText(String(obstruction.p), p.x + radius + 2, p.y - radius + 2);
      }
      ctx.restore();
    }
  }

  function drawGE3D(rect, items) {
    const scaleLabel = state.normScale === "linear" ? "N(q)" : "log N(q)";
    panel(
      rect,
      "Gaussian/Euler 3D cloud",
      "all visible node samples: x=Gaussian, y=Euler/gap, z=" + scaleLabel
    );
    const samples = collectGECloudSamples(items);
    const maxAbs = Math.max(0.15, ...samples.map(s => Math.max(Math.abs(s.p.x), Math.abs(s.p.y))));
    const maxNorm = Math.max(2, ...samples.map(s => s.p.n));
    const zValue = s => state.normScale === "linear"
      ? s.p.n / maxNorm
      : Math.log(s.p.n) / Math.log(maxNorm);
    const coords = samples.map(s => ({
      ...s,
      key: sampleKey(s),
      raw: s.p,
      p: {
        x: s.p.x / maxAbs,
        y: s.p.y / maxAbs,
        z: (zValue(s) - 0.5) * 1.7
      }
    })).sort((a, b) => project3(a.p, rect).z - project3(b.p, rect).z);
    state.hitRegions = [];

    ctx.save();
    ctx.fillStyle = colors.muted;
    ctx.font = "11px ui-sans-serif, system-ui";
    ctx.fillText("points = " + samples.length + "; z-axis uses " + scaleLabel, rect.x + 12, rect.y + 55);
    ctx.fillText("hover any point for q, N(q), Gaussian/Euler coordinates, Delta, and Theta", rect.x + 12, rect.y + 70);
    ctx.restore();

    const base = -0.85;
    ctx.save();
    ctx.strokeStyle = "#d8dee9";
    ctx.lineWidth = 1;
    for (let i = -4; i <= 4; i++) {
      const v = i / 4;
      let a = project3({x: -1, y: v, z: base}, rect);
      let b = project3({x: 1, y: v, z: base}, rect);
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
      a = project3({x: v, y: -1, z: base}, rect);
      b = project3({x: v, y: 1, z: base}, rect);
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
    }
    const origin = project3({x: 0, y: 0, z: base}, rect);
    const gx = project3({x: 1.08, y: 0, z: base}, rect);
    const ey = project3({x: 0, y: 1.08, z: base}, rect);
    const nz = project3({x: 0, y: 0, z: 0.95}, rect);
    ctx.strokeStyle = "rgba(15,23,42,0.45)";
    ctx.lineWidth = 1.3;
    ctx.beginPath(); ctx.moveTo(origin.x, origin.y); ctx.lineTo(gx.x, gx.y); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(origin.x, origin.y); ctx.lineTo(ey.x, ey.y); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(origin.x, origin.y); ctx.lineTo(nz.x, nz.y); ctx.stroke();
    ctx.fillStyle = colors.ink;
    ctx.font = "700 10px ui-sans-serif, system-ui";
    ctx.fillText("Gaussian", gx.x + 4, gx.y + 2);
    ctx.fillText("Euler/gap", ey.x + 4, ey.y + 2);
    ctx.fillText(scaleLabel, nz.x + 4, nz.y + 2);
    ctx.restore();

    for (const s of coords) {
      const p = project3(s.p, rect);
      const radius = dotRadius(coords.length, s.d.prime, 4.2, 2.5);
      state.hitRegions.push({x: p.x, y: p.y, r: Math.max(7, radius + 4), sample: s, key: s.key});
      ctx.save();
      ctx.fillStyle = colorFor(s.d);
      ctx.globalAlpha = s.d.prime ? 0.94 : 0.30;
      ctx.strokeStyle = "#0f172a";
      ctx.lineWidth = s.d.prime ? 0.8 : 0;
      ctx.beginPath();
      ctx.arc(p.x, p.y, radius, 0, Math.PI * 2);
      ctx.fill();
      if (s.d.prime) ctx.stroke();
      if (s.d.prime && s.d.norm <= 125 && s.f.delta === s.d.fiber[0].delta) {
        ctx.fillStyle = colors.ink;
        ctx.globalAlpha = 0.86;
        ctx.font = "700 9px ui-sans-serif, system-ui";
        ctx.fillText("N=" + s.d.norm, p.x + 5, p.y - 4);
      }
      ctx.restore();
    }
    const hover = coords.find(s => s.key === state.hoverKey);
    if (hover) {
      const p = project3(hover.p, rect);
      ctx.save();
      ctx.strokeStyle = "#0f172a";
      ctx.fillStyle = "rgba(255,255,255,0.92)";
      ctx.lineWidth = 1.4;
      ctx.beginPath();
      ctx.arc(p.x, p.y, 8, 0, Math.PI * 2);
      ctx.stroke();
      const lines = [
        hover.d.id + "  N=" + hover.d.norm,
        kindLabel(hover.d),
        "G=" + formatCoord(hover.raw.x) + " E=" + formatCoord(hover.raw.y),
        "Delta=" + hover.f.delta + " Theta=" + formatCoord(hover.f.theta)
      ];
      const boxW = 150;
      const boxH = 64;
      const bx = Math.min(rect.x + rect.w - boxW - 10, p.x + 12);
      const by = Math.max(rect.y + 48, Math.min(rect.y + rect.h - boxH - 10, p.y - boxH - 8));
      roundRect(bx, by, boxW, boxH, 8);
      ctx.fill();
      ctx.strokeStyle = "#d8dee9";
      ctx.stroke();
      ctx.fillStyle = colors.ink;
      ctx.font = "700 10px ui-sans-serif, system-ui";
      lines.forEach((line, i) => ctx.fillText(line, bx + 9, by + 15 + i * 13));
      ctx.restore();
    }
  }

  function drawFamilies3D(rect, items) {
    const scaleLabel = state.normScale === "linear" ? "N(q)" : "log N(q)";
    panel(
      rect,
      "prime family offsets",
      "x=D=b-a, y=S=a+b, z=" + scaleLabel + "; odd D families are prime-bearing"
    );
    const visible = items.filter(d => d.kind !== "unit");
    const maxAbs = Math.max(1, ...visible.map(d => Math.max(Math.abs(d.b - d.a), Math.abs(d.a + d.b))));
    const maxNorm = Math.max(2, ...visible.map(d => d.norm));
    const zValue = d => state.normScale === "linear"
      ? d.norm / maxNorm
      : Math.log(d.norm) / Math.log(maxNorm);
    const pts = visible.map(d => ({
      d,
      D: d.b - d.a,
      S: d.a + d.b,
      p: {
        x: (d.b - d.a) / maxAbs,
        y: (d.a + d.b) / maxAbs,
        z: (zValue(d) - 0.5) * 1.7
      }
    })).sort((a, b) => project3(a.p, rect).z - project3(b.p, rect).z);
    const motifs = detectFamilyMotifs(pts);
    const cycles = detectFamilyCycles(pts);
    state.familyMotifCounts = {
      squares: motifs.squares.length,
      runs3: motifs.runs3.length,
      runs4: motifs.runs4.length,
      splitPairs: motifs.splitPairs.length,
      cellCoveredAtoms: motifs.cellCoveredAtoms,
      uncoveredAtoms: motifs.uncoveredAtoms
    };
    state.familyCycleCounts = cycles.counts;
    state.familyCycleCounts.target = cycles.target ? cycles.target.d.id : "none";
    const defects = collectFamilyDefects(pts);
    state.familyDefectCounts = defects.counts;
    state.familyWallFactors = defects.proposals;
    state.familyClassifiers = defects.classifiers;

    state.hitRegions = [];
    ctx.save();
    ctx.fillStyle = colors.muted;
    ctx.font = "11px ui-sans-serif, system-ui";
    ctx.fillText("N(q) = (S^2 + D^2) / 2; D=b-a, S=a+b", rect.x + 12, rect.y + 55);
    ctx.fillText("odd D: prime-bearing; even D: composite-bearing except N=2", rect.x + 12, rect.y + 70);
    if (state.familyPatterns) {
      ctx.fillText(
        "motifs: " + motifs.squares.length + " squares, " + motifs.runs3.length + " three-runs, " + motifs.runs4.length + " four-runs",
        rect.x + 12,
        rect.y + 85
      );
      ctx.fillText(
        "odd-split pairs: " + motifs.splitPairs.length + ", cell-covered atoms: " + motifs.cellCoveredAtoms + ", uncovered atoms: " + motifs.uncoveredAtoms,
        rect.x + 12,
        rect.y + 100
      );
    }
    if (state.familyCycles) {
      const y0 = state.familyPatterns ? 115 : 85;
      ctx.fillText(
        "target " + state.familyCycleCounts.target + ": " + cycles.counts.cycles + " closed cycles, covered atoms: " + cycles.counts.coveredAtoms + ", field area: " + cycles.counts.area.toFixed(0),
        rect.x + 12,
        rect.y + y0
      );
    }
    if (state.familyDefects) {
      const defectY = 85 + (state.familyPatterns ? 30 : 0) + (state.familyCycles ? 15 : 0);
      ctx.fillText(
        "defects: " + defects.counts.classifiedCorners + " classified corners, " + defects.counts.failedCorners + " failed corners",
        rect.x + 12,
        rect.y + defectY
      );
      ctx.fillText(
        "classifier pairs: " + defects.counts.pairCandidates + " of " + defects.counts.candidates + " candidates",
        rect.x + 12,
        rect.y + defectY + 15
      );
    }
    if (state.familyWalls) {
      const wallY = 85 + (state.familyPatterns ? 30 : 0) + (state.familyCycles ? 15 : 0) + (state.familyDefects ? 30 : 0);
      ctx.fillText(
        "walls: " + defects.counts.walls + " shared gcd links touching " + defects.counts.walledCorners + " failed corners",
        rect.x + 12,
        rect.y + wallY
      );
    }
    ctx.restore();

    const base = -0.85;
    ctx.save();
    ctx.lineWidth = 1;
    const dLimit = Math.ceil(maxAbs);
    for (let D = -dLimit; D <= dLimit; D++) {
      const x = D / maxAbs;
      const a = project3({x, y: -1, z: base}, rect);
      const b = project3({x, y: 1, z: base}, rect);
      const major = D === 0 || Math.abs(D) % 10 === 0;
      ctx.strokeStyle = Math.abs(D % 2) === 1 ? "rgba(220,38,38,0.18)" : "rgba(100,116,139,0.11)";
      ctx.lineWidth = major ? 1.25 : (Math.abs(D % 2) === 1 ? 0.95 : 0.65);
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
    }
    for (let S = -dLimit; S <= dLimit; S++) {
      const y = S / maxAbs;
      const a = project3({x: -1, y, z: base}, rect);
      const b = project3({x: 1, y, z: base}, rect);
      const major = S === 0 || Math.abs(S) % 10 === 0;
      ctx.strokeStyle = major ? "rgba(100,116,139,0.24)" : "rgba(216,222,233,0.52)";
      ctx.lineWidth = major ? 1.15 : 0.65;
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
    }
    const origin = project3({x: 0, y: 0, z: base}, rect);
    const dx = project3({x: 1.08, y: 0, z: base}, rect);
    const sy = project3({x: 0, y: 1.08, z: base}, rect);
    const nz = project3({x: 0, y: 0, z: 0.95}, rect);
    ctx.strokeStyle = "rgba(15,23,42,0.45)";
    ctx.lineWidth = 1.3;
    ctx.beginPath(); ctx.moveTo(origin.x, origin.y); ctx.lineTo(dx.x, dx.y); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(origin.x, origin.y); ctx.lineTo(sy.x, sy.y); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(origin.x, origin.y); ctx.lineTo(nz.x, nz.y); ctx.stroke();
    ctx.fillStyle = colors.ink;
    ctx.font = "700 10px ui-sans-serif, system-ui";
    ctx.fillText("D=b-a", dx.x + 4, dx.y + 2);
    ctx.fillText("S=a+b", sy.x + 4, sy.y + 2);
    ctx.fillText(scaleLabel, nz.x + 4, nz.y + 2);
    ctx.restore();

    if (state.familyDefects) drawFamilyDefectSkeleton(rect, defects);
    if (state.familyWalls) drawFamilyWalls(rect, defects);
    if (state.familyCycles) drawFamilyCycles(rect, cycles);
    if (state.familyPatterns) drawFamilyMotifs(rect, motifs);

    for (const item of pts) {
      const p = project3(item.p, rect);
      const radius = dotRadius(pts.length, item.d.prime, 4.4, 2.6);
      state.hitRegions.push({
        x: p.x,
        y: p.y,
        r: Math.max(7, radius + 4),
        sample: {
          d: item.d,
          f: item.d.fiber[0],
          raw: {x: item.D, y: item.S},
          family: true
        },
        key: "family|" + item.d.id
      });
      ctx.save();
      ctx.fillStyle = colorFor(item.d);
      ctx.globalAlpha = item.d.prime ? 0.94 : 0.28;
      ctx.strokeStyle = "#0f172a";
      ctx.lineWidth = item.d.prime ? 0.8 : 0;
      ctx.beginPath();
      ctx.arc(p.x, p.y, radius, 0, Math.PI * 2);
      ctx.fill();
      if (item.d.prime) ctx.stroke();
      if (item.d.prime && item.d.norm <= 125) {
        ctx.fillStyle = colors.ink;
        ctx.globalAlpha = 0.86;
        ctx.font = "700 9px ui-sans-serif, system-ui";
        ctx.fillText("N=" + item.d.norm, p.x + 5, p.y - 4);
      }
      ctx.restore();
    }
    if (state.familyDefects) drawFamilyDefectMarkers(rect, defects);
    const hover = pts.find(item => "family|" + item.d.id === state.hoverKey);
    if (hover) {
      const p = project3(hover.p, rect);
      ctx.save();
      ctx.strokeStyle = "#0f172a";
      ctx.fillStyle = "rgba(255,255,255,0.92)";
      ctx.lineWidth = 1.4;
      ctx.beginPath();
      ctx.arc(p.x, p.y, 8, 0, Math.PI * 2);
      ctx.stroke();
      const lines = [
        hover.d.id + "  N=" + hover.d.norm,
        kindLabel(hover.d),
        "D=" + hover.D + " S=" + hover.S,
        "N=(S^2+D^2)/2"
      ];
      const boxW = 150;
      const boxH = 64;
      const bx = Math.min(rect.x + rect.w - boxW - 10, p.x + 12);
      const by = Math.max(rect.y + 48, Math.min(rect.y + rect.h - boxH - 10, p.y - boxH - 8));
      roundRect(bx, by, boxW, boxH, 8);
      ctx.fill();
      ctx.strokeStyle = "#d8dee9";
      ctx.stroke();
      ctx.fillStyle = colors.ink;
      ctx.font = "700 10px ui-sans-serif, system-ui";
      lines.forEach((line, i) => ctx.fillText(line, bx + 9, by + 15 + i * 13));
      ctx.restore();
    }
  }

  function familyItems(items) {
    const visible = items.filter(d => d.kind !== "unit");
    const maxAbs = Math.max(1, ...visible.map(d => Math.max(Math.abs(d.b - d.a), Math.abs(d.a + d.b))));
    return {
      maxAbs,
      pts: visible.map(d => ({
        d,
        D: d.b - d.a,
        S: d.a + d.b
      }))
    };
  }

  function cycleSupportOptions(current, target, path, byField) {
    const compatible = item => item && (item.d.prime || item.d.id === target.d.id);
    const itemAt = (D, S) => byField.get(familyKey(D, S));
    const optionKey = option => option.kind + "|" + option.coords.map(([D, S]) => D + "," + S).join(";");
    const options = [];
    const seen = new Set();
    const vectors = supportStepVectors();
    const pushRect = (u, v) => {
      const det = u.dx * v.dy - u.dy * v.dx;
      if (det === 0) return;
      const dot = u.dx * v.dx + u.dy * v.dy;
      if (dot !== 0) return;
      const coords = [
        [current.D, current.S],
        [current.D + u.dx, current.S + u.dy],
        [current.D + u.dx + v.dx, current.S + u.dy + v.dy],
        [current.D + v.dx, current.S + v.dy]
      ];
      const items = coords.map(([D, S]) => itemAt(D, S));
      if (!items.every(compatible)) return;
      const unique = new Set(items.map(item => familyKey(item.D, item.S)));
      if (unique.size !== 4) return;
      const canonical = Array.from(unique).sort().join("|");
      if (seen.has(canonical)) return;
      seen.add(canonical);
      const area = Math.abs(det) / 4;
      const option = {
        kind: "rect " + u.name + " x " + v.name,
        coords,
        items,
        next: items[2],
        hitCoord: [
          current.D + (u.dx + v.dx) / 2,
          current.S + (u.dy + v.dy) / 2
        ],
        loopIds: items.map(item => item.d.id),
        area,
        key: ""
      };
      option.key = optionKey(option);
      options.push(option);
    };
    for (let i = 0; i < vectors.length; i++) {
      for (let j = i + 1; j < vectors.length; j++) pushRect(vectors[i], vectors[j]);
    }
    return options
      .sort((a, b) => b.area - a.area)
      .slice(0, 72);
  }

  function cyclePolygonArea(items) {
    let s = 0;
    for (let i = 0; i < items.length; i++) {
      const p = items[i];
      const q = items[(i + 1) % items.length];
      s += p.D * q.S - q.D * p.S;
    }
    return Math.abs(s) / 8;
  }

  function drawCycleBuilder(rect, items) {
    panel(rect, "cycle builder", "assume target atom; draw compatible support rectangles as closed field cycles");
    const {pts} = familyItems(items);
    const byField = new Map(pts.map(item => [familyKey(item.D, item.S), item]));
    const primeBearing = pts.filter(item => isPrimeBearingFamilyCoord(item.D, item.S));
    let target = state.cycleTargetId ? pts.find(item => item.d.id === state.cycleTargetId) : null;
    if (!target) {
      target = primeBearing.find(item => item.d.prime) || primeBearing[0] || pts[0];
      state.cycleTargetId = target?.d.id || null;
      state.cyclePathIds = target ? [target.d.id] : [];
      state.cycleLoops = [];
    }
    if (!target) return;
    if (!state.cyclePathIds.length || state.cyclePathIds[0] !== target.d.id) state.cyclePathIds = [target.d.id];
    const path = state.cyclePathIds.map(id => pts.find(item => item.d.id === id)).filter(Boolean);
    if (!path.length || path[0].d.id !== target.d.id) {
      state.cyclePathIds = [target.d.id];
      path.length = 0;
      path.push(target);
    }
    const current = path[path.length - 1];
    const options = cycleSupportOptions(current, target, path, byField);
    const loopItems = state.cycleLoops
      .map(loop => loop.map(id => pts.find(item => item.d.id === id)).filter(Boolean))
      .filter(loop => loop.length >= 4);
    const allSupport = [...path, ...options.flatMap(option => option.items), ...loopItems.flat()];
    const localRadius = Math.max(
      18,
      ...allSupport.map(item => Math.hypot(item.D - target.D, item.S - target.S))
    ) + 6;
    const local = pts.filter(item => Math.abs(item.D - target.D) <= localRadius && Math.abs(item.S - target.S) <= localRadius);
    const defects = local.filter(item => isPrimeBearingFamilyCoord(item.D, item.S) && !item.d.prime && item.d.id !== target.d.id);
    const scale = Math.min(rect.w, rect.h) * 0.42 / localRadius;
    const toXY = item => ({
      x: rect.x + rect.w * 0.50 + (item.D - target.D) * scale,
      y: rect.y + rect.h * 0.56 - (item.S - target.S) * scale
    });
    const toXYCoord = ([D, S]) => ({
      x: rect.x + rect.w * 0.50 + (D - target.D) * scale,
      y: rect.y + rect.h * 0.56 - (S - target.S) * scale
    });

    const loopArea = loopItems.reduce((sum, loop) => sum + cyclePolygonArea(loop), 0);
    const maxPathRadius = Math.max(0, ...path.map(item => Math.hypot(item.D - target.D, item.S - target.S)));
    state.cycleBuilderCounts = {
      options: options.length,
      defects: defects.length,
      loops: loopItems.length,
      area: loopArea,
      radius: maxPathRadius
    };

    ctx.save();
    ctx.strokeStyle = "rgba(216,222,233,0.62)";
    ctx.lineWidth = 0.8;
    const gridStep = 2;
    for (let d = Math.ceil((target.D - localRadius) / gridStep) * gridStep; d <= target.D + localRadius; d += gridStep) {
      const a = toXYCoord([d, target.S - localRadius]);
      const b = toXYCoord([d, target.S + localRadius]);
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
    }
    for (let s = Math.ceil((target.S - localRadius) / gridStep) * gridStep; s <= target.S + localRadius; s += gridStep) {
      const a = toXYCoord([target.D - localRadius, s]);
      const b = toXYCoord([target.D + localRadius, s]);
      ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
    }
    ctx.restore();

    ctx.save();
    ctx.fillStyle = colors.muted;
    ctx.font = "11px ui-sans-serif, system-ui";
    ctx.fillText("target " + target.d.id + " (N=" + target.d.norm + "), branch radius " + maxPathRadius.toFixed(1), rect.x + 12, rect.y + 55);
    ctx.fillText("valid options: " + options.length + ", known local defects: " + defects.length + ", closed loops: " + loopItems.length + ", loop area: " + loopArea.toFixed(1), rect.x + 12, rect.y + 70);
    ctx.fillText("click any local node to set target; hover/click a teal rectangle to add its closed support area", rect.x + 12, rect.y + 85);
    ctx.restore();

    for (const loop of loopItems) {
      const poly = loop.map(toXY);
      ctx.save();
      ctx.fillStyle = colors.cycleFill;
      ctx.strokeStyle = colors.cycleStroke;
      ctx.globalAlpha = 0.14;
      ctx.beginPath();
      poly.forEach((p, i) => i ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y));
      ctx.closePath();
      ctx.fill();
      ctx.globalAlpha = 0.58;
      ctx.lineWidth = 1.6;
      ctx.stroke();
      ctx.restore();
    }

    for (const defect of defects) {
      const p = toXY(defect);
      ctx.save();
      ctx.strokeStyle = colors.composite;
      ctx.fillStyle = "rgba(100,116,139,0.18)";
      ctx.lineWidth = 1.3;
      ctx.beginPath();
      ctx.arc(p.x, p.y, 5, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(p.x - 4, p.y - 4);
      ctx.lineTo(p.x + 4, p.y + 4);
      ctx.moveTo(p.x + 4, p.y - 4);
      ctx.lineTo(p.x - 4, p.y + 4);
      ctx.stroke();
      ctx.restore();
    }

    const hoverOptionKey = state.hoverKey && state.hoverKey.startsWith("cycleOption|") ? state.hoverKey.slice("cycleOption|".length) : null;
    for (const option of options) {
      const points = option.coords.map(toXYCoord);
      const isHover = option.key === hoverOptionKey;
      ctx.save();
      ctx.strokeStyle = isHover ? colors.motifSplit : colors.cycleStroke;
      ctx.fillStyle = isHover ? "rgba(168,85,247,0.11)" : "rgba(20,184,166,0.075)";
      ctx.globalAlpha = isHover ? 0.95 : 0.72;
      ctx.lineWidth = isHover ? 2.4 : 1.35;
      ctx.lineJoin = "round";
      ctx.lineCap = "round";
      ctx.beginPath();
      points.forEach((p, i) => i ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y));
      ctx.closePath();
      ctx.fill();
      ctx.stroke();
      const end = option.hitCoord ? toXYCoord(option.hitCoord) : toXY(option.next);
      ctx.beginPath();
      ctx.arc(end.x, end.y, isHover ? 6 : 4.5, 0, Math.PI * 2);
      ctx.fillStyle = isHover ? colors.motifSplit : colors.cycleFill;
      ctx.fill();
      ctx.restore();
      state.hitRegions.push({
        x: end.x,
        y: end.y,
        r: 10,
        key: "cycleOption|" + option.key,
        sample: {d: option.next.d, f: option.next.d.fiber[0], raw: {x: option.next.D, y: option.next.S}, family: true},
        action: {type: "cycleOption", option}
      });
    }

    if (path.length > 1) {
      const pathPts = path.map(toXY);
      ctx.save();
      ctx.strokeStyle = colors.ink;
      ctx.lineWidth = 2.2;
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      ctx.beginPath();
      pathPts.forEach((p, i) => i ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y));
      ctx.stroke();
      ctx.restore();
    }

    for (const item of local) {
      const p = toXY(item);
      const isTarget = item.d.id === target.d.id;
      const inPath = state.cyclePathIds.includes(item.d.id);
      const r = isTarget ? 8 : (inPath ? 5.8 : dotRadius(local.length, item.d.prime, 3.4, 2.1));
      ctx.save();
      ctx.fillStyle = isTarget ? colors.cycleFill : colorFor(item.d);
      ctx.globalAlpha = item.d.prime || isTarget ? 0.95 : 0.24;
      ctx.strokeStyle = isTarget ? colors.cycleStroke : "#0f172a";
      ctx.lineWidth = isTarget ? 2.2 : (item.d.prime ? 0.7 : 0);
      ctx.beginPath();
      ctx.arc(p.x, p.y, r, 0, Math.PI * 2);
      ctx.fill();
      if (item.d.prime || isTarget) ctx.stroke();
      ctx.restore();
      state.hitRegions.push({
        x: p.x,
        y: p.y,
        r: Math.max(8, r + 4),
        key: "cycleNode|" + item.d.id,
        sample: {d: item.d, f: item.d.fiber[0], raw: {x: item.D, y: item.S}, family: true},
        action: {type: "cycleTarget", id: item.d.id}
      });
    }

    const hoverOption = options.find(option => "cycleOption|" + option.key === state.hoverKey);
    if (hoverOption) {
      const p = hoverOption.hitCoord ? toXYCoord(hoverOption.hitCoord) : toXY(hoverOption.next);
      const support = hoverOption.items.map(item => item.d.id).join(", ");
      ctx.save();
      ctx.fillStyle = "rgba(255,255,255,0.94)";
      ctx.strokeStyle = "#d8dee9";
      ctx.lineWidth = 1;
      const boxW = 220;
      const boxH = 66;
      const bx = Math.min(rect.x + rect.w - boxW - 12, p.x + 12);
      const by = Math.max(rect.y + 48, Math.min(rect.y + rect.h - boxH - 12, p.y - boxH - 10));
      roundRect(bx, by, boxW, boxH, 8);
      ctx.fill();
      ctx.stroke();
      ctx.fillStyle = colors.ink;
      ctx.font = "800 10px ui-sans-serif, system-ui";
      ctx.fillText(hoverOption.kind, bx + 9, by + 16);
      ctx.font = "10px ui-sans-serif, system-ui";
      ctx.fillText("area: " + hoverOption.area.toFixed(1), bx + 9, by + 32);
      ctx.fillText("support: " + support.slice(0, 34), bx + 9, by + 48);
      ctx.restore();
    }
  }

  function colorFor(d) {
    if (state.inertOverlay && d.inertDivisor) return colors.inertHandle;
    return colors[d.kind] || colors.composite;
  }

  function drawLattice(rect, items) {
    panel(rect, "denominator projection pi_K", "atoms have no nontrivial factorization chord");
    const visible = items.filter(d => d.kind !== "unit");
    const {scale, maxAxis} = latticeScale(rect, visible);
    const ox = rect.x + rect.w * 0.50;
    const oy = rect.y + rect.h * 0.58;
    const toXY = d => ({x: ox + d.a * scale, y: oy - d.b * scale});

    ctx.save();
    ctx.strokeStyle = "#e5eaf2";
    ctx.lineWidth = 1;
    for (let i = -maxAxis; i <= maxAxis; i++) {
      ctx.beginPath(); ctx.moveTo(ox - maxAxis * scale, oy - i * scale); ctx.lineTo(ox + maxAxis * scale, oy - i * scale); ctx.stroke();
      ctx.beginPath(); ctx.moveTo(ox + i * scale, oy - maxAxis * scale); ctx.lineTo(ox + i * scale, oy + maxAxis * scale); ctx.stroke();
    }
    ctx.strokeStyle = "#94a3b8";
    ctx.beginPath(); ctx.moveTo(ox - maxAxis * scale, oy); ctx.lineTo(ox + maxAxis * scale, oy); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(ox, oy - maxAxis * scale); ctx.lineTo(ox, oy + maxAxis * scale); ctx.stroke();
    ctx.restore();

    if (state.mode !== "fibers") {
      ctx.save();
      ctx.strokeStyle = "rgba(100,116,139,0.22)";
      ctx.lineWidth = 0.8;
      for (const e of DATA.edges) {
        const a = byId.get(e.from), b = byId.get(e.to);
        if (!a || !b || a.norm > state.normLimit || b.norm > state.normLimit) continue;
        const p = toXY(a), q = toXY(b);
        ctx.beginPath(); ctx.moveTo(p.x, p.y); ctx.lineTo(q.x, q.y); ctx.stroke();
      }
      ctx.restore();
    }

    for (const d of visible) {
      const p = toXY(d);
      const r = dotRadius(visible.length, d.prime, 5.5, 3.4);
      ctx.save();
      ctx.fillStyle = colorFor(d);
      ctx.globalAlpha = d.prime ? 0.96 : 0.42;
      ctx.strokeStyle = "#0f172a";
      ctx.lineWidth = d.prime ? 0.8 : 0;
      ctx.beginPath();
      ctx.arc(p.x, p.y, r, 0, Math.PI * 2);
      ctx.fill();
      if (d.prime) ctx.stroke();
      if (d.prime && d.norm <= 125) {
        ctx.fillStyle = colorFor(d);
        ctx.font = "700 10px ui-sans-serif, system-ui";
        ctx.fillText(d.id, p.x + 7, p.y - 5);
      }
      ctx.restore();
    }
  }

  function drawResidual(rect, items) {
    panel(rect, "compact-dual fixed locus", "residual R = N(pi)^(1 - 2 sigma)");
    const primes = items.filter(d => d.prime && d.kind !== "unit").sort((a, b) => a.norm - b.norm);
    const pad = {l: 42, r: 15, t: 52, b: 34};
    const x0 = rect.x + pad.l, y0 = rect.y + rect.h - pad.b;
    const ww = rect.w - pad.l - pad.r, hh = rect.h - pad.t - pad.b;
    const vals = primes.map(d => ({d, r: Math.pow(d.norm, 1 - 2 * state.sigma)}));
    const maxLog = Math.max(1, ...primes.map(d => Math.log(d.norm)));
    const logs = vals.map(v => Math.log(v.r));
    const span = Math.max(0.5, ...logs.map(v => Math.abs(v)));
    const yFor = logv => y0 - hh * (0.5 + 0.42 * logv / span);
    const xFor = n => x0 + ww * Math.log(n) / maxLog;

    ctx.save();
    ctx.strokeStyle = "#d8dee9";
    ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(x0, y0 - hh / 2); ctx.lineTo(x0 + ww, y0 - hh / 2); ctx.stroke();
    ctx.fillStyle = colors.green;
    ctx.font = "800 11px ui-sans-serif, system-ui";
    ctx.fillText("R=1", x0 + 4, y0 - hh / 2 - 6);
    ctx.fillStyle = colors.muted;
    ctx.fillText("sigma = " + state.sigma.toFixed(2), rect.x + rect.w - 92, rect.y + 24);

    ctx.strokeStyle = "rgba(37,99,235,0.25)";
    for (const v of vals) {
      const x = xFor(v.d.norm);
      const y = yFor(Math.log(v.r));
      ctx.beginPath(); ctx.moveTo(x, y0 - hh / 2); ctx.lineTo(x, y); ctx.stroke();
      ctx.fillStyle = colorFor(v.d);
      ctx.globalAlpha = 0.88;
      ctx.beginPath(); ctx.arc(x, y, 3.5, 0, Math.PI * 2); ctx.fill();
    }
    ctx.globalAlpha = 1;
    ctx.fillStyle = colors.muted;
    ctx.font = "10px ui-sans-serif, system-ui";
    ctx.fillText("prime norm, log scale", x0, y0 + 22);
    ctx.restore();
  }

  function draw() {
    clear();
    const rects = panelRects();
    let items = activeClasses();
    if (state.mode !== "ge3d" && state.mode !== "families" && state.mode !== "cycleBuilder") {
      state.hitRegions = [];
      state.hoverSample = null;
      state.hoverKey = null;
    }
    if (state.mode !== "families") {
      state.familyMotifCounts = {squares: 0, runs3: 0, runs4: 0, splitPairs: 0, cellCoveredAtoms: 0, uncoveredAtoms: 0};
      state.familyCycleCounts = {cycles: 0, coveredAtoms: 0, area: 0, meanArea: 0, supportKinds: 0, target: "none"};
      state.familyDefectCounts = {candidates: 0, failedCorners: 0, classifiedCorners: 0, pairCandidates: 0, split: 0, inert: 0, ramified: 0, walls: 0, walledCorners: 0};
      state.familyWallFactors = new Map();
      state.familyClassifiers = new Map();
    }
    if (state.mode === "slice") {
      drawInvariantSlice(rects.fibers, items);
    } else if (state.mode === "primeResidual") {
      drawPrimeResidualSlice(rects.fibers, items);
    } else if (state.mode === "geCut") {
      drawGECut(rects.fibers, items);
    } else if (state.mode === "ge3d") {
      drawGE3D(rects.fibers, items);
    } else if (state.mode === "families") {
      drawFamilies3D(rects.fibers, items);
    } else if (state.mode === "cycleBuilder") {
      state.hitRegions = [];
      drawCycleBuilder(rects.fibers, items);
    } else {
      drawFibers(rects.fibers, items);
    }
    drawLattice(rects.lattice, items);
    drawResidual(rects.residual, DATA.classes.filter(d => d.norm <= state.normLimit));
    updateSide(items);
  }

  function updateSide(items) {
    const primes = items.filter(d => d.prime);
    const comp = items.filter(d => d.kind === "composite");
    const inertHandles = items.filter(d => d.inertDivisor);
    controls.stats.innerHTML = [
      metric("visible classes", items.length),
      metric("visible atoms", primes.length),
      metric("composites", comp.length),
      metric("inert handles", inertHandles.length),
      metric("norm limit", state.normLimit),
      metric("fixed-locus sigma", state.sigma.toFixed(2)),
      metric("slice axis", state.sliceAxis),
      metric("slice Theta", state.thetaLevel.toFixed(2)),
      metric("Euler cut", state.eulerCut.toFixed(2)),
      metric("G/E 3D z", state.normScale === "linear" ? "N(q)" : "log N(q)"),
      metric("family squares", state.familyMotifCounts.squares),
      metric("family 3-runs", state.familyMotifCounts.runs3),
      metric("family 4-runs", state.familyMotifCounts.runs4),
      metric("odd-split pairs", state.familyMotifCounts.splitPairs),
      metric("cell-covered atoms", state.familyMotifCounts.cellCoveredAtoms),
      metric("uncovered atoms", state.familyMotifCounts.uncoveredAtoms),
      metric("cycle target", state.familyCycleCounts.target),
      metric("closed cycles", state.familyCycleCounts.cycles),
      metric("cycle-covered atoms", state.familyCycleCounts.coveredAtoms),
      metric("cycle support kinds", state.familyCycleCounts.supportKinds),
      metric("cycle field area", state.familyCycleCounts.area.toFixed(0)),
      metric("mean cycle area", state.familyCycleCounts.meanArea.toFixed(1)),
      metric("builder options", state.cycleBuilderCounts.options),
      metric("builder defects", state.cycleBuilderCounts.defects),
      metric("builder loops", state.cycleBuilderCounts.loops),
      metric("builder loop area", state.cycleBuilderCounts.area.toFixed(1)),
      metric("builder radius", state.cycleBuilderCounts.radius.toFixed(1)),
      metric("defect candidates", state.familyDefectCounts.candidates),
      metric("defect corners", state.familyDefectCounts.failedCorners),
      metric("classified defects", state.familyDefectCounts.classifiedCorners),
      metric("split defects", state.familyDefectCounts.split),
      metric("inert defects", state.familyDefectCounts.inert),
      metric("ramified defects", state.familyDefectCounts.ramified),
      metric("gcd walls", state.familyDefectCounts.walls),
      metric("wall-factor corners", state.familyDefectCounts.walledCorners),
      metric("zoom", state.zoom.toFixed(2) + "x")
    ].join("");
    const chosen = state.hoverSample?.d || state.hover || primes[0] || items[0];
    if (!chosen) {
      controls.selected.textContent = "No visible node.";
      return;
    }
    const fibers = chosen.fiber.slice(0, state.fiberCount).map(f => `<span class="pill">p=${f.p}, Delta=${f.delta}</span>`).join("");
    const factors = chosen.nontrivialFactors.length
      ? chosen.nontrivialFactors.map(pair => `<span class="pill">${pair[0]} * ${pair[1]}</span>`).join("")
      : `<span class="pill">unit-trivial only</span>`;
    const wallFactors = state.familyWallFactors.get(chosen.id);
    const classifier = state.familyClassifiers.get(chosen.id);
    const wallFactorPills = wallFactors?.length
      ? wallFactors.map(g => `<span class="pill">gcd wall ${g}</span>`).join("")
      : "";
    controls.selected.innerHTML = `
      ${metric("q", chosen.id)}
      ${metric("kind", kindLabel(chosen))}
      ${metric("N(q)", chosen.norm)}
      ${metric("tau([q])", chosen.tau)}
      ${metric("inert divisor", chosen.inertDivisor || "none")}
      ${classifier ? metric("defect classifier", classifierLabel(classifier)) : ""}
      ${wallFactors?.length ? metric("motif wall gcd", wallFactors.join(", ")) : ""}
      ${state.hoverSample ? metric(state.hoverSample.family ? "D=b-a" : "Gaussian coord", formatCoord(state.hoverSample.raw.x)) : ""}
      ${state.hoverSample ? metric(state.hoverSample.family ? "S=a+b" : "Euler/gap coord", formatCoord(state.hoverSample.raw.y)) : ""}
      ${state.hoverSample ? metric("fiber p", state.hoverSample.f.p) : ""}
      ${state.hoverSample ? metric("Delta", state.hoverSample.f.delta) : ""}
      ${state.hoverSample ? metric("Theta", formatCoord(state.hoverSample.f.theta)) : ""}
      <div style="margin-top:8px"><b>fiber samples</b><br>${fibers}</div>
      ${wallFactorPills ? `<div style="margin-top:8px"><b>motif wall proposals</b><br>${wallFactorPills}</div>` : ""}
      <div style="margin-top:8px"><b>factorization reading</b><br>${factors}</div>
    `;
  }

  function metric(label, value) {
    return `<div class="metric"><span>${label}</span><b>${value}</b></div>`;
  }

  function setMode(mode) {
    state.mode = mode;
    for (const id of ["viewAll", "viewPrimes", "viewFibers", "viewSlice", "viewPrimeResidual", "viewGECut", "viewGE3D", "viewFamilies", "viewCycleBuilder", "viewResidual"]) {
      document.getElementById(id).classList.remove("active");
    }
    if (mode === "all") document.getElementById("viewAll").classList.add("active");
    if (mode === "primes") document.getElementById("viewPrimes").classList.add("active");
    if (mode === "fibers") document.getElementById("viewFibers").classList.add("active");
    if (mode === "slice") document.getElementById("viewSlice").classList.add("active");
    if (mode === "primeResidual") document.getElementById("viewPrimeResidual").classList.add("active");
    if (mode === "geCut") document.getElementById("viewGECut").classList.add("active");
    if (mode === "ge3d") document.getElementById("viewGE3D").classList.add("active");
    if (mode === "families") document.getElementById("viewFamilies").classList.add("active");
    if (mode === "cycleBuilder") document.getElementById("viewCycleBuilder").classList.add("active");
    if (mode === "residual") document.getElementById("viewResidual").classList.add("active");
    draw();
  }

  function hitAtEvent(e) {
    const rect = canvas.getBoundingClientRect();
    const x = e.clientX - rect.left;
    const y = e.clientY - rect.top;
    if (state.mode === "cycleBuilder") {
      for (let i = state.hitRegions.length - 1; i >= 0; i--) {
        const h = state.hitRegions[i];
        if (!h.key?.startsWith("cycleOption|")) continue;
        const dx = x - h.x;
        const dy = y - h.y;
        if (dx * dx + dy * dy <= h.r * h.r) return h;
      }
    }
    for (let i = state.hitRegions.length - 1; i >= 0; i--) {
      const h = state.hitRegions[i];
      const dx = x - h.x;
      const dy = y - h.y;
      if (dx * dx + dy * dy <= h.r * h.r) return h;
    }
    return null;
  }

  function handleCycleBuilderAction(action) {
    if (!action) return false;
    if (action.type === "cycleTarget") {
      state.cycleTargetId = action.id;
      state.cyclePathIds = [action.id];
      state.cycleLoops = [];
      state.hoverKey = null;
      state.hoverSample = null;
      draw();
      return true;
    }
    if (action.type === "cycleOption") {
      const option = action.option;
      const targetId = state.cycleTargetId || state.cyclePathIds[0];
      const nextId = option.next.d.id;
      if (!targetId) return false;
      if (option.loopIds?.length >= 4) {
        state.cycleLoops.push(option.loopIds.slice());
        state.cyclePathIds = [targetId];
      } else if (nextId === targetId && state.cyclePathIds.length >= 4) {
        state.cycleLoops.push(state.cyclePathIds.slice());
        state.cyclePathIds = [targetId];
      } else if (!state.cyclePathIds.includes(nextId)) {
        state.cyclePathIds.push(nextId);
      }
      state.hoverKey = null;
      state.hoverSample = null;
      draw();
      return true;
    }
    return false;
  }

  function wire() {
    document.getElementById("viewAll").addEventListener("click", () => setMode("all"));
    document.getElementById("viewPrimes").addEventListener("click", () => setMode("primes"));
    document.getElementById("viewFibers").addEventListener("click", () => setMode("fibers"));
    document.getElementById("viewSlice").addEventListener("click", () => setMode("slice"));
    document.getElementById("viewPrimeResidual").addEventListener("click", () => setMode("primeResidual"));
    document.getElementById("viewGECut").addEventListener("click", () => setMode("geCut"));
    document.getElementById("viewGE3D").addEventListener("click", () => setMode("ge3d"));
    document.getElementById("viewFamilies").addEventListener("click", () => setMode("families"));
    document.getElementById("viewCycleBuilder").addEventListener("click", () => setMode("cycleBuilder"));
    document.getElementById("viewResidual").addEventListener("click", () => setMode("residual"));
    controls.auto.addEventListener("click", () => {
      state.auto = !state.auto;
      controls.auto.classList.toggle("active", state.auto);
    });
    controls.viewNAxis.addEventListener("click", () => {
      setMode("families");
      state.auto = false;
      controls.auto.classList.remove("active");
      state.yaw = 0;
      state.pitch = 0;
      state.panX = 0;
      state.panY = 0;
      draw();
    });
    controls.inertToggle.addEventListener("click", () => {
      state.inertOverlay = !state.inertOverlay;
      controls.inertToggle.classList.toggle("active", state.inertOverlay);
      draw();
    });
    controls.patternToggle.addEventListener("click", () => {
      state.familyPatterns = !state.familyPatterns;
      controls.patternToggle.classList.toggle("active", state.familyPatterns);
      if (state.familyPatterns && state.mode !== "families") setMode("families");
      else draw();
    });
    controls.cycleToggle.addEventListener("click", () => {
      state.familyCycles = !state.familyCycles;
      controls.cycleToggle.classList.toggle("active", state.familyCycles);
      if (state.familyCycles && state.mode !== "families") setMode("families");
      else draw();
    });
    controls.defectToggle.addEventListener("click", () => {
      state.familyDefects = !state.familyDefects;
      controls.defectToggle.classList.toggle("active", state.familyDefects);
      if (!state.familyDefects) {
        state.familyWalls = false;
        controls.wallToggle.classList.remove("active");
      }
      if (state.familyDefects && state.mode !== "families") setMode("families");
      else draw();
    });
    controls.wallToggle.addEventListener("click", () => {
      state.familyWalls = !state.familyWalls;
      controls.wallToggle.classList.toggle("active", state.familyWalls);
      if (state.familyWalls) {
        state.familyDefects = true;
        controls.defectToggle.classList.add("active");
      }
      if (state.familyWalls && state.mode !== "families") setMode("families");
      else draw();
    });
    controls.normScale.addEventListener("click", () => {
      state.normScale = state.normScale === "log" ? "linear" : "log";
      controls.normScale.textContent = state.normScale === "log" ? "z logN" : "z N";
      controls.normScale.classList.toggle("active", state.normScale === "linear");
      draw();
    });
    controls.normLimit.addEventListener("input", e => {
      state.normLimit = Number(e.target.value);
      controls.normOut.textContent = String(state.normLimit);
      draw();
    });
    controls.sigma.addEventListener("input", e => {
      state.sigma = Number(e.target.value);
      controls.sigmaOut.textContent = state.sigma.toFixed(2);
      draw();
    });
    controls.fibers.addEventListener("input", e => {
      state.fiberCount = Number(e.target.value);
      controls.fibersOut.textContent = String(state.fiberCount);
      draw();
    });
    controls.thetaLevel.addEventListener("input", e => {
      state.thetaLevel = Number(e.target.value);
      controls.thetaOut.textContent = state.thetaLevel.toFixed(2);
      draw();
    });
    controls.sliceOffset.addEventListener("input", e => {
      state.sliceOffset = Number(e.target.value);
      controls.sliceOut.textContent = state.sliceOffset.toFixed(2);
      draw();
    });
    controls.eulerCut.addEventListener("input", e => {
      state.eulerCut = Number(e.target.value);
      controls.eulerOut.textContent = state.eulerCut.toFixed(2);
      draw();
    });
    controls.sliceAxis.addEventListener("change", e => {
      state.sliceAxis = e.target.value;
      draw();
    });
    canvas.addEventListener("pointerdown", e => {
      if (state.mode === "cycleBuilder" && e.button === 0) {
        const hit = hitAtEvent(e);
        if (hit?.action && handleCycleBuilderAction(hit.action)) {
          e.preventDefault();
          return;
        }
      }
      canvas.setPointerCapture(e.pointerId);
      state.drag = {
        x: e.clientX,
        y: e.clientY,
        yaw: state.yaw,
        pitch: state.pitch,
        panX: state.panX,
        panY: state.panY,
        mode: e.shiftKey && e.button === 0 ? "pan" : "rotate"
      };
    });
    canvas.addEventListener("pointermove", e => {
      if (!state.drag) {
        const rect = canvas.getBoundingClientRect();
        const x = e.clientX - rect.left;
        const y = e.clientY - rect.top;
        let hit = null;
        for (let i = state.hitRegions.length - 1; i >= 0; i--) {
          const h = state.hitRegions[i];
          const dx = x - h.x;
          const dy = y - h.y;
          if (dx * dx + dy * dy <= h.r * h.r) {
            hit = h;
            break;
          }
        }
        const nextKey = hit ? hit.key : null;
        if (nextKey !== state.hoverKey) {
          state.hoverKey = nextKey;
          state.hoverSample = hit ? hit.sample : null;
          draw();
        }
        return;
      }
      const dx = e.clientX - state.drag.x;
      const dy = e.clientY - state.drag.y;
      if (state.drag.mode === "pan") {
        state.panX = state.drag.panX + dx;
        state.panY = state.drag.panY + dy;
      } else {
        state.yaw = state.drag.yaw + dx * 0.008;
        state.pitch = state.drag.pitch + dy * 0.006;
      }
      draw();
    });
    canvas.addEventListener("pointerup", () => { state.drag = null; });
    canvas.addEventListener("wheel", e => {
      e.preventDefault();
      const factor = Math.exp(-e.deltaY * 0.0012);
      state.zoom = Math.max(0.35, Math.min(5.0, state.zoom * factor));
      draw();
    }, {passive: false});
    canvas.addEventListener("pointerleave", () => {
      if (state.hoverKey || state.hoverSample) {
        state.hoverKey = null;
        state.hoverSample = null;
        draw();
      }
    });
    window.addEventListener("resize", resize);
  }

  function tick() {
    if (state.auto) {
      state.yaw += 0.006;
      draw();
    }
    requestAnimationFrame(tick);
  }

  wire();
  resize();
  tick();
})();
</script>
</body>
</html>
"""


def main() -> None:
    data = generate_data(30000)
    html = HTML.replace("__DATA__", json.dumps(data, separators=(",", ":")))
    path = OUT / "compact_dual_prime_viewer.html"
    path.write_text(html, encoding="utf-8")
    print(f"wrote {path}")
    print(f"classes={len(data['classes'])} primes={len(data['primes'])} max_norm={data['maxNorm']}")


if __name__ == "__main__":
    main()
