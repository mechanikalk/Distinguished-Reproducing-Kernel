# Arbitrary Hermitian exterior/polar transfer — checked scratch checkpoint

The scratch source is `/private/tmp/ArbitraryHermitianTransfer.lean`, namespace `ArbitraryHermitianDraft`. It passes direct Lean 4.29.1 compilation with `-DwarningAsError=true`, one thread, and no output artifact. The separate audit copy checks 13 exact signatures and all 71 public source declarations (42 theorems). Every axiom set is contained in `{propext, Classical.choice, Quot.sound}`. No repository source, ledger, or build target was changed.

## Exact carrier and domain

Let `V` be any complex module with `FiniteDimensional ℂ V` and `Module.finrank ℂ V = 3`. Let `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`, assume its intrinsic `B.Nondegenerate`, and assume `∀ x y, B y x = star (B x y)`. Thus the first variable is linear and the second conjugate-linear. No positive-definiteness, fixed signature, orthogonal basis, Hermitian isometry, classification theorem, invertible Gram hypothesis, or desired modulus identity is supplied as an input. An ordinary basis is constructed from dimension three. Gram invertibility is proved from intrinsic nondegeneracy.

The chosen volume is an actual nonzero alternating map `ν : V [⋀^Fin 3]→ₗ[ℂ] ℂ`. The exterior space is Mathlib's actual `⋀[ℂ]^2 V`. The two geometric domains are exactly `inducedForm B e u u ≠ 0` and `inducedForm B e v v ≠ 0`. The corresponding pole non-nullness follows. No nonzero mixed pairing is required.

## Checked source clauses

Source: `algebraic/compact-dual-invariants/tex/main.tex`, CDI corollary “Exterior spread and side-polar spread”, lines 4447–4452, with proof 4454–4465 and normalized packet definition 4297–4318.

| Clause | Checked declaration / source line |
|---|---|
| Genuine induced exterior pairing, with determinant on decomposables | `inducedForm_decomposable`, scratch line 185 |
| The induced pairing does not depend on the ordinary coordinate basis | `inducedForm_basis_independent`, line 204 |
| The induced form is Hermitian and nondegenerate on the entire exterior square | `inducedForm_hermitian`, line 198; `inducedSesq_nondegenerate`, line 508 |
| The volume/Riesz identification is a genuine conjugate-linear equivalence | `volumePoleEquiv`, line 282 |
| Correct Riesz convention and unique pole: `B x p = ν ![a,b,x]` | `arbitrary_volume_riesz`, line 291; `arbitrary_volume_riesz_unique`, line 306 |
| The volume pole is basis-independent | `volumePole_basis_independent`, line 317 |
| A common real, nonzero normalization factor controls all pole pairings | `volume_pole_pairing`, line 351; `volumeFactor_real`, line 337; `volumeFactor_nonzero`, line 342 |
| Exterior pair modulus equals polar pair modulus | `arbitrary_volume_modulus`, line 365 |
| Exterior determinant quadrance is actual projection spread of the poles | `arbitrary_volume_polar_spread`, line 413 |
| The decomposable exterior vector represents the actual homogeneous polar plane | `represented_plane_eq_polar`, line 429 |
| The same identification holds for Mathlib projective subspaces | `represented_projective_line_eq_polar`, line 477 |
| Dimension-three wrapper requires no chosen basis or covariance law | `arbitrary_three_dimensional_exterior_polar`, line 490 |
| Genuine projectivization of the invertible conjugate-linear pole map | `projectivePoleEquiv`, line 533 |
| Every nonzero volume form gives the same actual projective pole map | `projectivePole_volume_independent`, line 559 |

The common factor is derived to be `(Complex.normSq (ν e) : ℂ) * (gram B e).det⁻¹`. It is real and nonzero; it need not be positive. The pairing formula is `B (P u) (P v) = factor * star (inducedForm B e u v)`. Conjugation is essential for the first-slot-linear convention. This is the correct arbitrary-carrier form of the source's informal Hermitian Lagrange argument. The factor and conjugation cancel in the normalized modulus because both self-pairings are real.

The dimension-only wrapper concludes both

```
pairModulus B (P u) (P v) = exteriorModulus B (basisThree hdim) u v
projectionQuadrance B (P u) (P v) = 1 - exteriorModulus B (basisThree hdim) u v
```

Here `projectionQuadrance` is constructed from the actual residual `x - (B x p / B p p) • p`; its formula is proved. It is not introduced as a synonym for `1 - pairModulus`.

## Boundaries retained

- The source's Hermitian-dual identification implicitly needs a nondegenerate carrier. This hypothesis is explicit; the draft does not assert the claim for a degenerate form. If the literal wording is read to permit degenerate forms, that wording needs qualification.
- This is a checked scratch checkpoint only. No main-module integration, umbrella build, final audit promotion, or internal `ProofMember` certification is claimed.
- The generic normalized modulus is currently a function of non-null exterior representatives. The actual projective pole equivalence, volume independence, and projectivized represented-plane/polar equality are proved. A separate generic quotient-valued modulus API and generic equal-spanning-pair descent API are not packaged in this draft. The central equality holds for every exterior representative satisfying the displayed non-null hypotheses.
- The existing signed source does not change, and the later manuscript's false first-slot Riesz convention is not endorsed.

The only use of `Concise.ExteriorGeometry` in the generic construction is the already proved actual exterior-square cross-coordinate linear equivalence for `Fin 3 → ℂ`. The arbitrary Gram pairing identity, nondegeneracy, volume normalization, and polar-modulus equality are proved here; no signed Hermitian classification is imported or assumed.
