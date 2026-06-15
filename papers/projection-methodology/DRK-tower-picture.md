# The DRK Reproduction Tower — a comprehensive exploratory picture

**Status: exploration, not proof.** This note records the organizing picture that emerged
from the projection walk-through (2026-06, with Karl). It is a *frame* for how the existing
papers fit together, grounded in their actual citation/forcing structure — not a new claim.
Every "→" below is a forcing-dependency that exists in the repo (verified against the papers'
`\cite` graph), not an invented link.

---

## The one-line picture

> There is **one recursion** — the DRK closure tower `K ⊊ Σ ⊊ Σ' ⊊ …` whose **unique fixed
> point is CH²** (the Fixed Point Law). The recursion **branches** (manyverse / reorigin) but
> every branch is the *same* fixed point. The **physical constants are the invariants of the
> recursion** — each forced at the depth where reproduction first requires it, then carried
> unchanged down every branch. The different "theories" are **readouts at different depths**
> of the one tower; the **atoms** of each readout (states, fringes, particles, primes) are the
> features that survive the recursion.

The visualization question that started this ("can we draw a Brillouin zone of reciprocal
space, are the special points particles?") is answered: **the picture is not a space with
points. It is a derivation tree, ordered by forcing-depth, with invariants threaded down the
branches.** CH² is homogeneous (every interior point has the same U(2) stabilizer), so there
are no "special points" inside it — the structure lives in the *recursion*, not in locations.

---

## The tower, by forcing-depth

Each layer is forced by the one above it. The right column is the **invariant first forced at
that depth** — derived once there, reused (never re-derived) everywhere below. Readouts are the
theories you get by evaluating the tower at that depth.

```
DEPTH 0  — THE LAW
  DRK closure law:  T_K(Σ) = (K, Σ'),   K ⊊ Σ ⊊ Σ'
  Fixed Point Law:  exact non-projective closure has a UNIQUE fixed point
        │            invariants forced here: exponent 3  [K = c(1-⟨z,w⟩)^{-3}]
        │                                    metric identity  g_Φ̂ = ½ g_K
        │                                    normalized overlap  Φ̂ = (1-‖z‖²)^{3/2}
        ▼
DEPTH 1  — THE FIXED POINT (geometry selection)
  (Σ, g_*) ≅ CH²   [No Free Parameters / FPL]
        │            invariants forced here: complex dim n = 2  (n-1=1 absorber ⟹ n=2)
        │                                    real dim 4,  signature (2,1)
        ▼
   ┌─────────────────────────────┬──────────────────────────────┐
   ▼                             ▼                              ▼
DEPTH 2a — DIAGONAL READOUT   DEPTH 2b — SYMMETRY READOUT    DEPTH 2c — ARITHMETIC READOUT
  Thermodynamics                Finite Closure Symmetry         Prime equation
  reads K(z,z)                  reads stabilizer of CH²         reads Gaussian-rational
        │                             │                          locus + denominator [q]
  invariants forced:            invariants forced:              ── SEAM (see below) ──
   measure (1-‖z‖²)^{-4}          S(U(3)×U(2)) ≅                 uses CH² + exponent 3
   shell exponent 2n-1 = 3        (SU(3)×SU(2)×U(1))/Z₆          (depth 0), but does NOT
   β_sat = 2,  T_sat = ½          quotient charges               inherit the depth-2a/2b
   contrast slope 3/2             {0, -1, 2/3, -1/3}             invariant chain
        ▼                             ▼
DEPTH 3 — RESPONSE-JET READOUTS  (build on geometry + symmetry)
  Unified Closure-Response Eq. / Generalized Forces / Particle excitations / Projection
  read the jet  J_K = {T_K, R_a, H_ab, T_abc, …}  over sectors {q, u, A, Θ}
        │
  atoms here: particles = stable, exactly-reclosed, irreducible Ĝ_fin-equivariant jet rows
              fields    = collapsed (weak-limit) sector representatives
              fringes   = phase-sector (A) second-response readout  [projection-methodology]
        ▼
DEPTH 4 — BRANCHING (realizations, not law)
  Manyverse / reorigin / cosmological rebranching
  the tower REBRANCHES, but every branch shares: same closure law, same CH², same
  contact/Planck unit, same invariants.  Branching is in realizations, never in the law.
```

---

## The two key structural facts (verified against the repo)

**1. Unique law, branched realizations (tower-vs-tree, resolved).**
FPL gives a *unique* fixed point CH². The tower *can* rebranch (manyverse, finite-boundary-load)
— so it is a tree, not a ladder — but the fixed-point law forbids the branches from differing:
every branch is the same CH² under the same law, sharing the invariant contact/Planck unit. So
the topology is **a tree of identical fixed points, glued by reproduction.** Branching lives in
the realizations; invariants are shared across the whole tree.

**2. Constants are invariants of the recursion (verified by the citation graph).**
Each constant is derived once at its forcing-depth and *reused, never re-derived* downstream.
The dependency arrow is strict:

  geometry (n=2, sig (2,1), exp 3)
    → dimension forcing (real dim 4)
    → thermodynamic saturation (β=2, T=½, measure exp 4)
    → finite symmetry (Z₆, charges {0,-1,⅔,-⅓})
    → response/particles (all imported, no new constants)

**The dependency graph of the papers IS the depth structure of the tower.** This is the
falsifiable, already-true core of the picture: the constants appear in exactly the order the
recursion forces them, and nobody re-derives an upstream constant.

Citation evidence (from `\cite` graph): thermodynamics → {drk, fixedpoint}; finite-closure →
{drk, fpl}; UCRE → {DRK, FPL, Forces, Thermo}; particle-excitations → {DRK, FPL,
FiniteClosureSymmetry, UCRE, SectoralResponse}; projection → {DRK, FPL, Forces, Thermo, UCRE}.
Each paper cites strictly upstream; none re-derives a downstream-of-itself constant.

---

## The one honest seam: where does arithmetic sit?

The constant-threading is overwhelmingly the **analytic/geometric** chain (depths 2a, 2b, 3).
The **prime/arithmetic readout (2c) does NOT appear in the invariant chain.** Its citation set
is {DRK, FPL, Logicality, "Math only exists in CH²"} — it hangs off the **seed (depth 0–1)**,
using CH² and exponent 3, but it does *not* cite thermodynamics, finite-symmetry, or UCRE, and
it inherits *none* of their forced constants (β=2, Z₆, charges, measure exponent).

So the status is precise:
- **Physics readouts (2a, 2b, 3): one tower, shared invariants, depth = forcing-order.** Solid.
- **Arithmetic readout (2c): same manifold and same seed kernel, but its place in the invariant
  chain is unmapped.** It is confirmed *on the tower* (uses CH² + exp 3) but not confirmed to
  inherit the *forced constants*.

This localizes the "one tower or two?" question exactly: **does the arithmetic readout inherit
the forced physical constants, or does it run on an independent invariant set that merely shares
the CH² manifold?** That is the cleanest open question the picture produces, and the natural
next probe. A concrete handle: does the **gap Δ = N(q) - ‖p‖²** (the arithmetic node's diagonal
datum) couple to the response jet Σ' / the forced constants — or is it independent of them?

---

## What this reframes

- **"Brillouin zone of reciprocal space" → derivation tree ordered by forcing-depth.** No space
  with points; the structure is the recursion.
- **"Are the special points particles?" → no; particles are stable jet rows at depth 3.** CH²
  homogeneity forbids special interior points; the rep content (charges {0,-1,⅔,-⅓}, the
  SU(3)×SU(2)×U(1) package) lives in the *symmetry readout* (2b) and is *carried by* the jet,
  not located in the manifold.
- **"The cross terms are where the physics is" → the diagonal/off-diagonal split IS the closure
  law's (K, Σ') split.** K (diagonal, preserved) = thermodynamics/equilibrium; Σ'
  (off-diagonal, produced) = response/particles/fringes. The recurring "content is in the cross
  terms" is the same statement in every readout because it is `T_K(Σ)=(K,Σ')` read at different
  depths.
- **"Primes and particles, same kind of atom?" → both are recursion-survivors, but via different
  decompositions** (analytic (K,Σ') vs. arithmetic (Δ,[q])). Whether they're one notion or two
  is exactly the seam above.

---

## Particles, pinned down (2026-06, via equivariance test + Karl's K/Σ correction)

The four response sectors split by the closure law, and this is WRITTEN in the framework, not
just derivable. Decisive line, `generalized-forces/tex/main.tex:160-161`:
"The first two [q,u] arise from the state update, while the second two [A,Θ] arise from the
kernel-maintained comparison."

- **A, Θ are K-data.** Built from the normalized overlap Φ̂(X,Y)=K(X,Y)/√(K(X,X)K(Y,Y)),
  Ξ_K = log Φ̂ = −d_K + i S_K, with Θ:=d_K, A:=dS_K. Functions of K alone.
- **q, u are Σ-data.** q labels evaluation of the state Σ(q); u := d/dε Σ_ε(q)|₀ is the tangent
  to the update Σ→Σ'. u is *definitionally* the rate of production of Σ' — cannot be
  reconstructed from K.

**Equivariance test result (which makes the irrep/particle decomposition well-defined):**
The native stabilizer is the group that FIXES K. Therefore:
| Sector | In K or Σ? | Stabilizer action | Particle content |
|--------|-----------|--------------------|------------------|
| A (phase)   | K | clean (A is K-data, group fixes K) | gauge/force (adjoints SU(3),SU(2),U(1)_Q) |
| Θ (modulus) | K | clean (Θ is K-data)                | scalar / Higgs-like, dark/radial load     |
| q (config)  | Σ | partial (Σ not fixed by K-group)   | matter (configuration)                    |
| u (transport)| Σ | partial (u = tangent to Σ→Σ')     | matter (inertia/mass, H_uu)               |

So equivariance — hence clean irrep decomposition — is SOLID on the (A,Θ) sub-jet and PARTIAL
on (q,u). This is forced by the stabilizer being the K-stabilizer, not a coincidence.

**The pinned statement:**
> Bosons = K-irreps (direct): the K-sectors (A,Θ) carry clean stabilizer irreps because they
> ARE the maintained kernel the stabilizer fixes.
> Matter = Σ-content, quantum numbers INHERITED: the Σ-sectors (q,u) carry no clean irrep
> alone (u is the production of Σ'), but the reproduction requirement (Σ' must reproduce K)
> forces them compatible with the K-symmetry. That inheritance is carried by the cross-blocks
> H_uA, H_uΘ — equivalently the Schur owners H_{u|A}=H_uu−H_uA H_AA^{-1} H_Au. Matter gets its
> labels by being closed against the K-sector through the off-diagonal coupling.

**The boson/matter distinction IS the K/Σ distinction IS the strict-inclusion structure
K ⊊ Σ ⊊ Σ' of the DRK datum.** No imported fields, no imported algebra:
- the "Lie algebra" physics imports = the native K-stabilizer, acting on (A,Θ);
- the "fields" physics imports = the response jet; the four sectors are the four field-directions,
  split as (2 K-sectors: gauge+scalar) + (2 Σ-sectors: matter+transport).

**Open frontier (the recurring seam):** what extra structure lets the K-stabilizer act on q,u
— i.e. how matter acquires its symmetry labels concretely through reproduction-inheritance
(the H_uA/H_uΘ Schur mechanism). Same seam as the arithmetic gap and the dial-purity q-leak;
they keep converging on "the Σ-sectors / q,u / matter / production side."
```
