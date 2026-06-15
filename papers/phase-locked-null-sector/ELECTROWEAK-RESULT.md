# Electroweak vector sector from the A–Θ closure plane

Result derived in the particle-methodology thread (June 2026, with Karl). Recorded here
as a working result; candidate for its own manuscript. Inside closure, no imports — in
particular **no GUT / no SU(5) / no SO(10)**: those are not reference points and are not
used as sanity checks here. The electroweak structure and the mixing angle come directly
from the closure-forced finite symmetry S(U(3)×U(2)) ≅ (SU(3)×SU(2)×U(1))/Z₆ and the
A–Θ response plane. Nothing is fit; the charge weights are derived upstream
(finite-closure-symmetry-ch2) from triality mod Z₆.

## Setup

The A–Θ plane is the full complex maintained-kernel comparison Ξ_K = −Θ + iA (A = phase,
Θ = radial/modulus). Both are K-sector (maintained-kernel) data, so this cross-term is
symmetry-anchored. The relevant 2×2 K–K Hessian block is
  H_KK = [[H_AA, H_AΘ],[H_ΘA, H_ΘΘ]]
with, from the single-locus calibrations:
  H_AA = −ω²  (pure-A: massless, oscillatory phase — photon block)
  H_ΘΘ = +μ²  (pure-Θ: massive, positive by kernel convexity — scalar/dark block)
  H_AΘ        (electrogravitic phase–radial coupling, the off-diagonal)

## The vector content (W±, Z, γ) — structural, no import

The phase adjoint (Target-3 decomposition of H_AA) supplies the vectors. The electroweak-
shaped piece is ad(SU(2)) ⊕ u(1)_Q = 3 + 1 = four vector generators: W¹,W²,W³ and B.
H_AΘ couples each phase generator to the SAME neutral radial scalar Θ. Sorting by how each
generator can couple to a neutral scalar:

- **W¹, W² (off-diagonal SU(2))** — charged (raise/lower frame Cartan parity k=±1). Each
  couples to neutral Θ and eats a radial component independently → **massive, charged → W±.**
- **W³, B (neutral/diagonal)** — both neutral, couple to the same neutral Θ, so they **mix**
  through it: a 2×2 in (W³,B) giving one massless + one massive combination →
  **γ (massless, the Θ-decoupled combination) + Z (massive).**

So: four vectors → **W± (charged massive) + Z (neutral massive) + γ (neutral massless).**
The photon is massless because it is the neutral combination that DECOUPLES from Θ
(H_AΘ = 0 on it); masslessness is a decoupling selection, not an input. W,Z get their mass
by eating radial (Θ) components — and the radial scalar Θ is the pure-Θ massive neutral
scalar from the single-locus calibration. So **the Θ-scalar is the mass-giver for W and Z**
(Higgs-mechanism-shaped, but the "Higgs" is the native radial closure scalar).

## The mixing angle — parameter-free, from the Z₆ charge lattice

Photon = neutral combination decoupled from Θ; Z = orthogonal. Mixing angle:
  tan θ = g₁/g₂ = (U(1)_Q→Θ coupling)/(SU(2)→Θ coupling),
both projections of the single electrogravitic H_AΘ onto the two channels, with relative
normalization fixed by the Z₆ embedding Φ(A,B,ζ)=(ζ²A, ζ⁻³B) (carrier weight 2, frame
weight 3).

Canonical-normalization (same H_AΘ, same trace norm) gives the angle as a TRACE RATIO over
the closure-forced charge weights:

  **sin²θ_mix = Tr(T³²) / Tr(Q²)**

evaluated over a matter multiplet, where the charges are the Z₆-derived weights
{2/3, −1/3, 0, −1} (finite-closure-symmetry-ch2, from Q=(−2t+3w+3k)/6, triality t mod Z₆).

For the minimal multiplet (color triplet at {2/3 (×3 up), −1/3 (×3 down)} + frame doublet
at {0 neutral, −1 charged}):
  Tr(T³²) = (+1/2)² + (−1/2)² = 1/2          (only the SU(2) doublet is charged; triplet is
                                              an SU(2) singlet, T³=0)
  Tr(Q²)  = 3(2/3)² + 3(−1/3)² + 0² + (−1)²
          = 4/3 + 1/3 + 0 + 1 = 8/3
  **sin²θ_mix = (1/2)/(8/3) = 3/16 = 0.1875.**

This is parameter-free: the weights are derived, not assigned, and no hypercharges are
imported.

## Honest status

1. **Tree / closure-scale value.** sin²θ = 3/16 is a high-scale closure value. Comparison to
   the measured low-energy sin²θ_W requires running, and the closure scale is not yet fixed.
   So 3/16 is "parameter-free clean rational, right order," NOT yet a pass/fail vs. data.
2. **Multiplet-content dependent.** The trace ratio depends on the realized matter content
   (an OPEN closure-response question — the matter multiplicity is not yet pinned). Minimal
   (3,2)-content gives 3/16; adding e.g. a charged singlet at Q=−1 shifts Tr(Q²)→11/3 and
   sin²θ→3/22≈0.136. So the robust statement is the FORMULA sin²θ=Tr(T³²)/Tr(Q²) over the
   Z₆ lattice; the exact rational follows once the multiplet is fixed.
3. **Solid regardless of (1),(2):** the W±/Z/γ split itself (4 vectors → 2 charged massive +
   1 neutral massive + 1 neutral massless via Θ-decoupling) is structural and import-free.

## What ties together here

- pure-A (massless spin-1 charged carriers) → the photon survives as the Θ-decoupled mode
- pure-Θ (massive neutral spin-0 scalar) → the mass-giver for W,Z (eaten radial components)
- A–Θ mixing → W±, Z, γ with mixing angle = trace ratio over Z₆ charges
- the Z₆ charge weights {2/3,−1/3,0,−1} (finite-closure) → fix the mixing angle numerically

## Open / next

- [ ] pin the realized matter multiplet → fixes the exact rational for sin²θ
- [ ] fix the closure scale + run → enable comparison to measured sin²θ_W
- [ ] count the massive-vector multiplet fully (W³/B mixing per generator across the adjoint)
- [ ] candidate manuscript: "Electroweak vector sector and mixing angle from the A–Θ closure
      plane" — W/Z/γ split + sin²θ=Tr(T³²)/Tr(Q²)=3/16, fully inside closure.
