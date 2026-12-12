# Arbitrary Hermitian geometry — verified integration handoff

Owned source: `Concise/ArbitraryHermitianGeometry.lean`, namespace `Concise.ArbitraryHermitianGeometry`. Source: 869 lines, 96 public declarations, 63 theorems. A verbatim source copy plus 21 exact-signature queries and all 96 axiom queries compiled with Lean 4.29.1, `-DwarningAsError=true`, one thread, exit 0. All axiom sets are contained in `{propext, Classical.choice, Quot.sound}`. No Lake build, umbrella, checker, ledger, documentation, or other theorem module was edited. Temporary verification files live under `/private/tmp/ArbitraryHermitianGeometry.*`.

## Exact source correspondence

CDI `algebraic/compact-dual-invariants/tex/main.tex`, corollary **Exterior spread and side-polar spread**, assertion 4447–4452 and proof 4454–4465. Its normalized exterior line packet is defined at 4297–4318; generic equal-span packaging also supplies the broader contextual descent pattern at 4320–4324.

The arbitrary carrier has complex module structure, finite dimension three, a first-slot-linear and second-slot-conjugate-linear form `B`, intrinsic `B.Nondegenerate`, and Hermitian symmetry. The nondegeneracy requirement is implicit in the manuscript's Hermitian-dual identification and explicit here. No fixed signature, positive-definiteness, classification theorem, isometry to a signed model, Gram invertibility, or desired modulus identity is assumed. An ordinary basis is constructed from dimension, and the induced form, actual projective poles, and quotient exterior modulus are proved independent of it.

The volume is any actual nonzero alternating map `ν : V [⋀^Fin 3]→ₗ[ℂ] ℂ`. The two domains are precisely nonzero exterior self-pairings, formulated intrinsically on actual projective points. They imply nonzero representatives and non-null poles. A nonzero mixed pairing is not assumed. Equal-span descent constructs the volume `e.det` with its proved nonzeroness and needs no separately supplied volume existence premise.

| Clause | Exact declaration | Source line |
|---|---|---|
| Arbitrary dimension-three carrier, with no orthogonal basis or signature input | `Concise.ArbitraryHermitianGeometry.three_dimensional_projective_exterior_polar` | 854 |
| Intrinsic nondegeneracy implies Gram invertibility | `Concise.ArbitraryHermitianGeometry.gram_det_nonzero` | 157 |
| Actual exterior-square induced determinant pairing | `Concise.ArbitraryHermitianGeometry.inducedForm_decomposable` | 198 |
| Induced pairing is basis-independent | `Concise.ArbitraryHermitianGeometry.inducedForm_basis_independent` | 217 |
| Induced pairing is Hermitian and intrinsically nondegenerate | `Concise.ArbitraryHermitianGeometry.inducedSesq_nondegenerate` | 521 |
| Actual conjugate-linear volume/Riesz equivalence | `Concise.ArbitraryHermitianGeometry.volumePoleEquiv` | 295 |
| Unique pole with the correct first-slot-linear convention | `Concise.ArbitraryHermitianGeometry.arbitrary_volume_riesz_unique` | 319 |
| Derived common real nonzero volume normalization factor | `Concise.ArbitraryHermitianGeometry.volume_pole_pairing` | 364 |
| Actual projectivized represented-plane/polar identification | `Concise.ArbitraryHermitianGeometry.represented_projective_line_eq_polar` | 490 |
| Actual quotient-valued exterior modulus | `Concise.ArbitraryHermitianGeometry.projectiveExteriorModulus` | 703 |
| Actual quotient modulus and determinant quadrance equal polar readouts | `Concise.ArbitraryHermitianGeometry.projective_exterior_polar` | 746 |
| Non-nullness of projective poles is derived | `Concise.ArbitraryHermitianGeometry.projectivePole_nonnull` | 734 |
| Same actual projective pole for every nonzero volume form | `Concise.ArbitraryHermitianGeometry.projectivePole_volume_independent` | 572 |
| Same actual projective pole for every coordinate basis | `Concise.ArbitraryHermitianGeometry.projectivePole_basis_independent` | 763 |
| Same quotient exterior modulus for every coordinate basis | `Concise.ArbitraryHermitianGeometry.projectiveExteriorModulus_basis_independent` | 712 |
| Projection incidence and uniqueness are derived | `Concise.ArbitraryHermitianGeometry.projection_exists_unique` | 609 |
| Projective spread equals the actual projection residual norm ratio | `Concise.ArbitraryHermitianGeometry.projectiveSpread_eq_projection` | 725 |
| Equal represented spans imply proportional actual wedges | `Concise.ArbitraryHermitianGeometry.wedge_smul_of_span_eq` | 796 |
| Normalized modulus descends from equality of actual projective subspaces | `Concise.ArbitraryHermitianGeometry.exteriorModulus_projective_subspace_invariant` | 834 |

The volume factor is proved to be `(Complex.normSq (ν e) : ℂ) * (gram B e).det⁻¹`. It is real and nonzero, possibly negative. With `P = volumePoleEquiv ...`, the derived formula is

```
B (P u) (P v) = volumeFactor B e ν * star (inducedForm B e u v).
```

The conjugation is required by the first-slot-linear convention. Both the factor and conjugation cancel in the normalized modulus. This is a derivation through arbitrary Gram adjugates; it does not invoke Hermitian signature classification or assume an isometry to the two signed carrier models.

The actual projective endpoint `three_dimensional_projective_exterior_polar` states both

```
projectivePairModulus B (P u) (P v) = projectiveExteriorModulus B e u v
projectiveSpread B (P u) (P v) = 1 - projectiveExteriorModulus B e u v
```

where `u,v` are actual projective exterior points on the stated non-null locus, `P` is the actual projective pole equivalence, and `e` is constructed from `finrank = 3`.

`projectiveSpread` uses the source determinant-quadrance definition. Its geometric meaning is proved separately: the actual residual `x - (B x p / B p p) • p` is the unique vector incident to the polar plane whose displacement is along `p`, and its normalized norm is this spread. Thus the projection claim is not merely a naming convention for a complement.

Equal-span descent assumes equality of the represented homogeneous or actual projective subspaces, not supplied GL2 coefficients. Projection incidence gives proportional poles from equal kernels; the proved semilinear pole equivalence gives proportional genuine wedges; scalar rescaling proves normalized invariance.

## Scope and verification boundary

Under the explicitly nondegenerate interpretation of “Hermitian carrier,” no mathematical clause of CDI 4447–4452 remains unmatched by the listed declarations. A degenerate carrier is not covered, because its Hermitian-dual identification is not invertible. The later manuscript's incorrect first-slot Riesz formula is not asserted or repaired here.

This handoff does not claim internal `ProofMember` certification, source-ledger promotion, or the final repository-wide build/audit. Those remain owned by the parent task. Proposed source-inspected proof-route expectations are recorded separately; final compiled closure checking remains pending. In particular, the generic quotient constructor should be audited through scalar rescaling, while the induced determinant identity is a separate source-interpretation endpoint.
