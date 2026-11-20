# Premise inventory and source-correspondence ledger

Audit date: 2026-10-27. Scope: the standalone particle package, its frozen local
DRK/spectral dependencies, and the specifically identified live upstream
bridges below. The current source tree contains 64 `Particles` modules
and 55 frozen vendor modules. This document records mathematical scope; build
and dependency evidence belongs to the generated verification files. The current
[October 23 discharge report](DRK_PREMISE_DISCHARGE.md) gives the complete
new theorem map and a row for every originally questioned premise.

A proposition argument in a Lean theorem is a universally quantified condition
of that theorem. It is not an imported axiom, nor automatically an unproved
premise of the model. Three different questions must be answered separately:

1. What does the theorem actually assume about its arguments?
2. Does a concrete application prove those conditions for the same objects?
3. Does that application identify those objects with the paper's intended
   carrier, operator, readout, or physical interpretation?

A successful build or axiom audit addresses proof checking. It does not answer
the third question. An imported module also does not become a logical premise:
a declaration depends on the constants actually used in its type and proof.
Conversely, moving a condition into a subtype does not remove its mathematical
content. The domain and its construction must still be identified.

The machine-readable companion is
[`verification/premises.json`](../verification/premises.json). It inventories
all compiled local `Particles`, `Drk`, and `HilbertPolya` declarations, including
private/generated declarations, parameter types, proposition and instance
binders, and local type/body references. External library declarations are
outside that file's enumeration. It must be regenerated after source changes;
its totals should not be inferred from this curated ledger. In particular the
new construction, radial, response, depth, and concrete-discharge statements
must be present in the final regenerated inventory. The generator's binder
counts are not counts of independent model assumptions.

The [inherited-domain review](INHERITED_DOMAIN_CONTRACTS.md) additionally opens
the admitted-state, mode/orbit, group, section and radial carrier definitions.
The construction claims are checked through their compiled dependency graph in
[`verification/proof-dependencies.json`](../verification/proof-dependencies.json).
Its reviewed policy groups numerical endpoints with the actual source and
operator identifications needed to interpret them. In particular,
`three_positive_roots` is reviewed together with `characteristic_is_actual`,
the restriction's characteristic polynomial and the actual symbol-operator
bridge; a separately defined cubic's arithmetic would not suffice.

That guard rejects the conditional response/threshold/Casimir audit families,
the arbitrary normalized-mass lemmas, and chosen particle-table arithmetic in
these claim dependencies. It permits `ChargeArithmetic.centralCongruence`
and its generated equations, which define the actual central descent test.
Seven reviewed conditional-helper caller sets are checked, including callers
in the same module. The guard pins all source bodies reached by the bundles,
so adding a condition inside a subtype or changing a supplying proof triggers
review even if the public theorem has no new proposition argument. The
inventory does not export instantiated application arguments; the call-site
discharges below were reviewed in source and checked by Lean, not inferred
from the dependency graph alone.

Scope qualification: `NativeRadialSymbol.radialCasimir_matrix` computes the
defined response differential on actual kernel symbols. The geometric
metric-to-Laplacian derivation remains an upstream analytic calculation rather
than a Lean-certified bridge. No geometric or physical identification is
assumed to fill that gap.

The status words used below have precise meanings:

- **Certified:** proved for the actual supplied object, or discharged at the
  identified concrete call site.
- **Inherited domain:** a restriction in the existing construction; its
  preservation and concrete witnesses may be proved without deriving the
  restriction from a weaker specification.
- **Generic condition:** retained in a theorem about arbitrary supplied data.
  A concrete application still needs a witness of that condition.
- **Definition/choice:** an explicitly defined family, readout, convention,
  carrier, or example. It is not a proposition assumed as an axiom, but its
  selection or physical relevance does not follow merely from defining it.
- **Live bridge:** a proved upstream connection not yet available through the
  current standalone frozen imports.
- **Identification gap:** no cited theorem establishes the intended equality
  or physical interpretation. This is not a nonexistence theorem about the
  full theory.

## 1. The explicitly questioned hypotheses

### 1.1 Generator dimension, scalar quadratic, and trace

Source: [`Foundation.lean`](../Particles/Foundation.lean) and
[`GeneratedPremiseCertificates.lean`](../Particles/GeneratedPremiseCertificates.lean).

| Item | Exact theorem / condition | Current status and discharge |
|---|---|---|
| `hc` | `Foundation.dimension_bound_of_pair`: `c ≠ 0` | **Generic condition** for arbitrary pair-generated matrices. For the existing state generator, `c = -1`; `GeneratedPremiseCertificates.minus_one_ne_zero`, `admitted_generator_premises`, and `tangentReturn_premises` supply it. Setting `c=0` would permit zero generators in arbitrarily large dimensions. |
| `hq` | Same theorem: `tangentGenerator u v * tangentGenerator u v = c • 1` | **Certified** for the actual admitted generator by `admitted_generator_square`, using exactly the existing unit phase and unit direction. `tangentReturn_eq_stateGenerator` establishes that the retained return is that same generator. The arbitrary-dimensional theorem still needs its stated quadratic condition. |
| Former `ht` | Former trace-zero input to `dimension_bound_of_balanced_pair` | **Removed from the upper-bound theorem.** `dimension_bound_of_pair` proves the bound using only `hc,hq`; the historical name `dimension_bound_of_balanced_pair` now forwards that stronger theorem without `ht`. For actual states, `stateGenerator_trace_zero` independently proves trace zero directly from the companion formula, even before admission. |
| Finite matrix carrier | `[Fintype n] [DecidableEq n]`, with conclusion `Fintype.card n ≤ 2` | These specify the general finite matrix theorem. Its conclusion is an upper bound, not automatically exact dimension two or identification with an arbitrary proposed DRK construction. The actual packet already uses `Fin 2`. The live dimension-variable identification bridge is recorded in section 4. |

The new certificates concern the same implemented state generator and packet
return. They do not claim that writing an actual generator on `Fin 2` is itself
a proof selecting dimension two from all possible constructions.

### 1.2 Determinant lock and comparison

Sources: [`DeterminantLock.lean`](../Particles/DeterminantLock.lean),
[`DeterminantComparison.lean`](../Particles/DeterminantComparison.lean),
[`RankPairQuotient.lean`](../Particles/RankPairQuotient.lean), and
[`ProductConvention.lean`](../Particles/ProductConvention.lean).

| Item | Exact theorem / condition | Current status and discharge |
|---|---|---|
| `hz` | `DeterminantLock.scalar_map_locked`: `z ≠ 0` | **Generic condition** for a raw complex scalar. The concrete cover uses `z : Circle`, whose norm-one property supplies nonzeroness. |
| `hA` | `scalar_map_locked`: `A.det = 1` | **Certified by type and construction** for the `SU(3)` factor of `RankPairQuotient.Cover`. `cover` and `productCover` explicitly use this property. |
| `hB` | `scalar_map_locked`: `B.det = 1` | **Certified by type and construction** for the `SU(2)` factor, used by the same cover constructors. |
| Sixth-root witness | `central_kernel_witness`: `z^6 = 1` | **Generic condition** for arbitrary complex `z`. The actual `mu6` subgroup consists precisely of unit phases with this property. `kernelPhase_bijective` constructs the special-unitary factors using `z.property`. |
| Kernel necessity | `kernel_phase_sixth_root`: `A.det=1` and `(z^2) • A = 1` | The theorem derives the sixth-root condition from those inputs. The actual typed analogue is `mem_cover_kernel`, proved from cover-kernel membership and the special-unitary determinant. |
| `hv` | `DeterminantComparison.fixes_comparison_iff`: `v ≠ 0` | **Certified for the actual mode ratio.** `ConcretePremiseDischarge.comparisonReference_eq_one` calculates `det(H)/det(F)=1`; `split_comparisonReference` derives its covariance, and `split_preserves_comparison_iff` identifies its stabilizer. The generic nonzero condition remains necessary for arbitrary scalars. |

The raw determinant-lock and central-witness lemmas now have concrete
applications in `ConcretePremiseDischarge`, supplying typed determinant and
phase certificates. Their conditions are not unresolved mode inputs. The latter independently
proves cover surjectivity, its exact kernel, kernel order six, and the quotient
isomorphism. The determinant-equality convention and the determinant-product
convention are related by the proved dual-frame equivalence; the opposite
scalar exponent in the product convention is accounted for explicitly.

### 1.3 Central weights and scalar descent

Sources: [`TensorCharge.lean`](../Particles/TensorCharge.lean),
[`ChargeDescent.lean`](../Particles/ChargeDescent.lean), and
[`ScalarDescent.lean`](../Particles/ScalarDescent.lean).

| Item | Exact theorem / condition | Current status and discharge |
|---|---|---|
| `HasCentralWeights` | `weighted_descent` requires the actual central action `ρ(central z) = scalar I (z^(k-2*t-3*w))` | **Certified** for constructed color, frame, and tensor representations by `color_weights`, `frame_weights`, and `bifundamental_weights`. `bifundamental_descends` explicitly passes the last proof to `weighted_descent`. For an arbitrary representation the predicate remains something to calculate, not an assumed universal charge law. |
| Two tensor weight inputs | `tensor_weights`: `hρ`, `hσ` | `bifundamental_weights` supplies `color_weights k` and `frame_weights 0`. Weight addition follows from the actual Kronecker action. |
| Nonempty carrier | `weighted_descent [Nonempty I]`; `scalar_eq_one_iff [Nonempty n]` | Necessary for a scalar matrix to detect its scalar on this general interface. The actual finite carrier/frame index types are explicitly nonempty. Empty-dimensional representations cannot establish the same faithful scalar test. |
| Kernel inclusion | `ChargeDescent.descend`: `cover.ker ≤ ρ.ker` | **Generic condition** for constructing descent of an arbitrary homomorphism. `descends_iff` proves it is equivalent to descent, and the concrete weight theorems compute when it holds. It is not assumed for all integer weights. |
| `hirr` | `ScalarDescent.invariant_scalar_vanishes`: `IrreducibleAction rho` | **Certified** by actual block/fundamental irreducibility in `ConcretePremiseDischarge.positive_block_invariant_scalar_iff`, `color_fundamental_invariant_scalar_iff`, and `comparison_fundamental_invariant_scalar_iff`. |
| `hnontrivial` | Same theorem: `∃ g v, rho g v ≠ v` | **Certified** for the same positive blocks and color/comparison fundamental actions by explicit scalar or permutation witnesses in `ConcretePremiseDischarge`. Not asserted for the constant block. |
| `hinv` | Same theorem: `∀ g v, f (rho g v) = f v` for a linear scalar readout `f` | **Certified for a specified readout:** `sectionOrigin_invariant` and `positiveBlockOrigin_zero` derive invariance and vanishing of actual origin evaluation on positive blocks. An unidentified physical boundary readout still requires correspondence; arbitrary functionals are not assumed invariant. |

The actual descent endpoint fixes an integer weight modulo six and a
normalized rational weight modulo integers. It does not choose a preferred
integer representative, a particle table, or an electromagnetic generator.

### 1.4 Three-root, depth, response, parity, and Casimir conditions

Sources: [`GenerationAudit.lean`](../Particles/GenerationAudit.lean),
[`DepthLaw.lean`](../Particles/DepthLaw.lean),
[`ResponseAlgebra.lean`](../Particles/ResponseAlgebra.lean),
[`ParityAudit.lean`](../Particles/ParityAudit.lean), and
[`ColorCasimir.lean`](../Particles/ColorCasimir.lean).

| Item | Exact theorem / condition | Current status and correspondence |
|---|---|---|
| Nonzero cubic scale | `GenerationAudit.three_admissible_roots`, `hscale : scale ≠ 0` | **Certified for the actual radial restriction.** `RadialSelection.three_positive_roots` supplies monic scale one and proves nonzeroness. No physical lock normalization is asserted. |
| Same lock function | `hN : ∀x, N x = scale * cubic a b c x` | **Certified for the actual radial determinant** by `positiveRadial_charpoly`, `characteristic_eq`, and `characteristic_is_actual`. Identification with a different physical lock function remains open. |
| Distinct roots | `hab : a≠b`, `hac : a≠c`, `hbc : b≠c` | **Certified for the actual restriction:** values `3,8,15`, positivity, derivative simplicity and one-dimensional eigenspaces are proved in `RadialSelection`. |
| Admissibility of each root | `ha : P a`, `hb : P b`, `hc : P c` | **Certified for the spectral predicate `P x := 0 < x`.** Physical admissibility is not substituted for this proved predicate. |
| Positive normalization | `DepthLaw.normalized_mass_positive` and `zero_depth_not_massless`: `hm : 0<m0` | The new `KernelDepthReadout` proves positivity and origin normalization of the actual diagonal-kernel square root with no `m0`. A free physical normalization parameter is not constructed; the generic `hm` remains conditional. |
| Positive coupling | `ResponseAlgebra.phaseSchur_strict`: `hc : 0<c2` | **Generic condition** on an independent real parameter. The module does not construct a matrix entry `b` and prove `c2=‖b‖²`, much less strict nonzeroness of that same coupling. |
| Positive denominator | Same theorem: `hd : 0<omega2+lambda` | **Generic condition**. Lean's scalar division is total; `locked_null_iff` does not prove existence of an invertible denominator block or identify a genuine Schur complement. |
| Mixed-block signs | `mixed_no_zero`: `hw : 0<omega2`, `hm : 0<mu2`, `hc : 0≤c2` | **Generic conditions**, not supplied by any call site. A numerical decoupling counterexample is unconditional but concerns the displayed polynomial. |
| Null-line input | `reflection_swaps_null`: `h : theta=phase` | **Generic condition** transporting one equality under negation. It does not identify this reflection with a compact-dual continuation. |
| Threshold coefficient | `ParityAudit.exactly_one_threshold_below`: `ha : a≠0` | **Generic condition** for supplied thresholds `base±a`. Neither the actual coefficient nor the threshold formula is constructed here. |
| Nonzero natural label | `ColorCasimir.nonsinglet_lower_bound` and `intrinsic_threshold`: `p≠0 ∨ q≠0` | **Generic condition** on the inputs of a defined polynomial. Highest-weight correspondence, actual Casimir operator, kernel Hessian, and response threshold are separate identifications. The multiplier `3/4` in `intrinsic_threshold` is supplied in its statement. |

The radial root certificate now has the concrete application above, and the
depth identity has an actual kernel-readout bridge. The remaining response,
threshold, and Casimir audit conditions have no identified physical application.
Their counterexamples must not be promoted into nonexistence results for a
source-faithful full construction.

### 1.5 Selected matrices, seeds, phases, and candidate intertwiners

Sources: [`ModePhaseMatrices.lean`](../Particles/ModePhaseMatrices.lean),
[`ModeMatrixCoefficients.lean`](../Particles/ModeMatrixCoefficients.lean),
[`ModePhaseCopies.lean`](../Particles/ModePhaseCopies.lean),
[`FullFrameBifundamental.lean`](../Particles/FullFrameBifundamental.lean),
[`RectangularCoefficients.lean`](../Particles/RectangularCoefficients.lean), and
[`PhaseMatterObstruction.lean`](../Particles/PhaseMatterObstruction.lean).

| Item | Exact theorem / condition | Concrete discharge or limitation |
|---|---|---|
| `hU` | `ModePhaseMatrices.special`: `M† M=1` | `eigenbasis` supplies `eigen_unitary`; `permutation k` supplies `permutation_unitary k`. These are explicit finite calculations. |
| `hD` | Same constructor: `M.det=1` | `eigenbasis` supplies `eigen_det`; `permutation k` supplies `permutation_det k`. There is no unproved special-unitary certificate in these selected matrices. |
| `hX` | `ModeMatrixCoefficients.component_nonzero`: `X≠0` | `ModePhaseCopies.common_nonzero` supplies `ModePhaseMatrices.X0_ne_zero`. `FullFrameBifundamental.original_seed_nonzero` also proves every `XPhase k` nonzero. The arbitrary-seed theorem needs the condition because a zero seed yields zero coefficients. |
| `hY`, `hZ` | Rectangular coefficient injection, equivalence and dimension for arbitrary seeds | `basisSeed_nonzero` certifies all six eigenframe matrix-unit seeds; `rectangularSeed_nonzero` certifies all three selected seeds. `BifundamentalCopies.copyEquiv` explicitly supplies these proofs for both arguments. |
| `hz`, `hw` | `PhaseMatterObstruction.intertwiner_zero`: `z≠1`, `w≠1` | Generic conditions ensuring placement vanishes in those frozen sectors. Concrete imaginary phases discharge them by arithmetic. For the selected `Fin 3` list, `ModePhaseMatrices.phase_nontrivial` supplies each condition. |
| `hzw` | Same theorem: `z≠w` | Concrete imaginary phases are distinct by arithmetic. For selected unequal indices, `ModePhaseMatrices.phase_distinct` supplies this fact. |
| `z*z=-1` | `return_eigenFrame`, `frameWitness`, `frameWitness_ne_zero` | Certified for `z=i` and `z=-i`, producing actual nonzero frame witnesses. **It is false for `z=-1`.** The negative frozen sector is allowed to vanish when `Index` is empty; `empty_content_negative_sector_zero` proves precisely that edge case. |
| `hv` | `no_nonzero_equivalence`: a nonzero source-sector vector | The imaginary-phase application supplies `frameWitness` and `frameWitness_ne_zero`. No all-phase nonzero frozen-frame premise is silently asserted. |
| `hL` / `he` | A proposed map intertwines the displayed existing comparison symmetry | These define the property being tested and disproved. They are not assumed properties of an unconstructed physical map. `generatedComparison_preserves_returns` proves that the witness symmetry really preserves both actual return slots. |
| `hf` / `hp` | `invariant_nontrivial_phase_zero`: comparison-invariant function and uniform nontrivial successor phase | The theorem proves such a function is zero. `original_matter_no_nontrivial_phase_embedding` derives invariance of the image of the existing constant section from proposed equivariance; it does not assume every observable invariant. |
| Proposed embedding | `original_matter_no_nontrivial_phase_embedding`: equivariance `he` and a single phase `hp` for the entire image | This rules out an injective map with those simultaneous properties. The candidate conditions are not new requirements on all mode functions. The theorem concerns the original ten-dimensional section representation. |

The three adjoint seeds have calculated phases `(-1,i,-i)`;
`eigenphase`, `phase_distinct`, `phase_nontrivial`, and `phase_fourth` prove
the relevant equations. The three selected rectangular seeds likewise have
calculated phases `(-1,i,-i)` through `basisSeed_phase` and
`rectangularSeed_phase`. All are nonzero. They are different from frozen frame
vectors, for which only the imaginary phase witnesses above are used.

## 2. Remaining representation-side conditions

These entries account for proof inputs and implicit type restrictions that are
easily mistaken for new model premises.

| Source | Conditions / choices | Source-faithful status |
|---|---|---|
| `SharedCarrierFrame`, `AdmittedAction`, `ModeReconstruction` | Unit direction `hu`, unit phase `hδ`, and admitted-state predicate `hs` | Inherited from the existing valid-frame domain. Frame unitarity, determinant, transport preservation and successor preservation are proved from those conditions. `seedState` explicitly witnesses nonemptiness. `GeneratedPremiseCertificates.admitted_conditions` exposes the exact conditions without changing them. |
| `ModeOrbit.orbit_minimal` | A competing set contains normalized modes (`base`) and is closed under comparison (`closed`) | Universal characterization of the orbit already constructed. Neither condition is a new input to `orbitSet`. |
| `ModeOrbit.successor_unique` | A competing map is comparison-equivariant and agrees on normalized modes | Universal uniqueness test. `successor_equivariant` and `successor_extends` prove those facts for the constructed successor. |
| `ModePhaseGeometry`, `ModeFrameRight` | Equality of retained frame/state/content fields in injectivity lemmas | Ordinary equality tests used to prove extensionality and actual right-translation laws. Right translations are constructed mode equivalences; commutation with the comparison action is proved. They are not stipulated new actions. |
| `MatterRepresentation.carrier_only_trivial` | `p.val.2=1` | Specifies the pure carrier subgroup, on which content transport is proved trivial. It is not a claim that every comparison element has trivial frame part. |
| `MatterRepresentation.covering_kernel_trivial`, `FullModeCoordinates.covering_kernel_trivial` | `x ∈ cover.ker` | Tests kernel elements and proves they act trivially. `ModeActionDescent.actionKernel_eq` identifies the full action kernel with the calculated cover kernel. |
| `MatterDecomposition`, `MatterWeights`, `ReducedMatterPhaseObstruction.parity_homogeneous` | `Supported d c` | Restricts a generic coefficient vector to its homogeneous block. `include_supported` and `monomial_supported` prove it for the actual block/monomial applications. Homogeneous decomposition of the entire section carrier is separately exhaustive. |
| `MatterIrreducibility` | Invariant submodule `hW`, submodule membership `hc`, nonzero coordinate `hi`, matching degree indices | These occur within the proof of irreducibility and projection/mixing lemmas. `block_irreducible` does not assume irreducibility. Concrete mixing entries are calculated and block members supply their degree properties. |
| `MatterClassification` | Unequal block indices when ruling out equivalence; `[Fintype Index]` for an indexed count | Block dimensions `1,2,3,4` are derived. Per-slot multiplicity is one; the total indexed multiplicity is `Fintype.card Index`. No cardinality is selected for `Index`. |
| `ColorMatrixSpan.unitary_span` | Finite decidable nonempty carrier index | The actual frame and carrier types supply these instances. Matrix spanning and fundamental irreducibility are proved. The invariant-subspace hypotheses in intermediate lemmas are universally quantified tests used in that proof. |
| `FullModeSpan.linear_extension_unique`, `FullFrameColumns.linear_extension_unique` | A competing linear map agrees on actual mode readouts | The actual readouts are proved to span their envelopes, and actual action covariance is proved. Agreement is the uniqueness test, not a premise defining the constructed action. |
| `FullModeCycle` | Arbitrary `R : U FrameIndex` for a generic frozen operator; actual `s : AdmittedState true Index` for source correspondence | `readout_successor`, regeneration and `readout_iterate` relate the frozen-at-state operator to the actual nonlinear successor. `successor_fourth` is proved. There is no globally constant `R` assumed across all states. |
| `AdjointCarrier` | Off-diagonal index inequality, tracelessness, orbit-span membership | These are the domains of matrix-unit/traceless-span lemmas. The chosen off-diagonal seed satisfies them. `ModePhaseAdjoint.seed_orbit_span` proves the exact traceless orbit span and derives coefficient dimension eight. No irreducibility input is used to obtain that dimension. |
| `FullFrameColumns` | The chosen eigenbasis and column seeds | Their unitary/eigenvalue/nonzero properties are calculated. Actual readouts span all nine matrix coordinates; each coefficient copy has dimension three, with phases `i,-i,1`. The three columns do not have the three nontrivial phases. |
| `RectangularCoefficients.bilinear_detect`, `coefficients_zero_sandwich`, `combine_zero_sandwich` | An expression vanishes on every actual mode | These are kernel-detection implications. Consumers obtain the vanishing premise from equality/zero of coefficient functions. Actual realizable frames plus proved matrix spans establish detection; no independent H/F freedom is assumed beyond the determinant-compatible mode realization. |
| `BifundamentalCopies` | Nonzero arbitrary seeds for general equivalences; selected concrete seeds for the three-phase example | Concrete seeds discharge nonzeroness. Comparison-equivariant intertwiners, dimensions and actual successor phases are proved. The coefficient action is the dual of the covariant rectangular action. |
| `BifundamentalEnvelope` | Family of all six rectangular seed coefficient functionals | `coefficientEquiv` and `envelope_eq_span` prove the exact full linear span of all `H Y F†` scalar readouts. Its dimension is 36; phase block dimensions in order `(1,i,-1,-i)` are `(12,6,12,6)`. No seed-nonzero or independence premise remains in this endpoint. This does not exhaust every function on modes. |
| `MatterConstantQuotient.quotientMap_monomial_ne_zero` | `i≠0` | The constant coordinate is exactly what is removed. The later obstruction supplies `i=1` and `i=2` with finite proofs. The quotient and dimension nine are formally derived from the invariant constant line. |
| `MatterConstantQuotient.invariant_vector_zero` | A vector is fixed by every comparison element | This is the property tested; the theorem concludes such a vector is zero. It does not assert every quotient vector is fixed. |
| `ModeCycleParity` | Proposed map equivariance `he`, proposed uniform phase `hp`, parity eigenvector `hf`, and incompatible square character `hne` | The actual successor-square/generated-comparison bridge and its minus-identity frame are unconditional on admitted modes. The conditions concern a candidate realization. Surviving linear/quadratic monomials supply the concrete parity witnesses in the reduced obstruction. |
| `ReducedMatterPhaseObstruction` | Candidate linear map, equivariance, common actual-successor phase, and injectivity when testing existence | `not_realized_in_phase` negates the entire packaged existence claim for every complex phase and arbitrary `Index`; it needs no additional phase condition. It is not a prohibition on different observable representations. |
| `ReducedCycleSectors` | The formal constant quotient, retained nonzero monomial indices, and an actual admitted state | The quotient's phase dimensions `(1,3,2,3)` in order `(1,i,-1,-i)` and the actual-return diagonalization are derived. It does not replace the quotient with an independently supplied nine-dimensional carrier. |
| `RightTranslationAudit` | An arbitrary triple of existing right translations applied to the constant function | The explicit nonzero coefficient relation proves commuting translations alone do not imply independent copies. Positive adjoint/rectangular constructions prove independence separately. |

## 3. Definitions and inherited construction data

Not every important boundary appears as a named proposition binder. These
choices must remain visible even when every theorem in the construction has
been proved.

| Choice or domain | What is fixed / derived | What is not selected by that fact |
|---|---|---|
| Complex field | The particle construction works over `ℂ`. | A universal classification of all possible scalar systems and action laws. Live candidate exclusions concern explicitly specified real/complex/quaternionic/octonionic families. |
| Actual tangent dimension | `FrameIndex = Fin 2`; `CarrierIndex = Fin 2 ⊕ Fin 1`. The distinguished line gives the carrier's third coordinate. | An arbitrary-dimensional selection claim merely from these type aliases. The live dimension-variable theorem in section 4 is the relevant independent source connection. |
| Compact branch | Positive particle modules use `compact=true`. The compact kernel is the cubic with positive exponent `+3`; the noncompact branch has the inverse-power convention. | Derivation of the compact sign solely from the finite representation calculations. The cited four-family candidate certificate permits both complex kernel signs. The paper's former compact exponent `-3` must not be silently substituted. |
| Canonical kernel family | The dimension-variable proposal uses the family `K(compact,m+1)`; selecting `m=2` yields exponent three. Existing admitted states carry that canonical kernel internally. | Exhaustiveness over arbitrary kernel families or a proof that every unrestricted state carries this kernel. |
| Admission | `GluedAdmitted` fixes the internal kernel and the unit phase/direction conditions. Content membership is already in the state's type. | Derivation of these normalization conditions from a weaker bare state. Logicality's admission equivalence is real but its specification already includes this admitted predicate. |
| Quarter event and orientation | The existing evaluator applies the generated `Q`; on the admitted domain `Q²=-I`, so the specified event has fourth power one. Live `quarter_return_of_reproductive_branch` proves `exp((π/2)Q)=Q`. | Selection of that event evaluator or its orientation from every possible evolution law. |
| Content slots | `Index → sectionSpan compact`, with arbitrary `Index`. Compact cubic span dimension ten is proved. | Selection of three slots or a physical species/generation interpretation. Empty and infinite `Index` remain allowed in the mode/observable constructions. |
| Normalized modes versus full orbit | Normalized packets are the image of reconstruction. The full comparison orbit is a proved minimal invariant extension, with explicit coordinates and a uniquely extended successor. | Equality of that orbit with the normalized image: `orbit_strictly_larger` proves they differ. Only the shared subgroup preserves normalized modes. Physical interpretation of the orbit completion is separate. |
| Full-mode linear coordinates | Placement/frame/content readouts are injective and span the calculated linear envelope. | Linearity of the actual mode manifold or identification of its frozen fibers with global scalar functions on modes. |
| Original Matter | `Matter` names the existing kernel section span; it is not a postulated particle multiplet. Its degree blocks have sizes `1,2,3,4`. | The particle table, chirality, spacetime spin, or a count of generations. |
| Constant quotient | Quotient by the existing invariant constant line; equivariant decomposition gives surviving sizes `2,3,4`. | A physical rule requiring the quotient, or three equivalent blocks: the sizes and phase/parity results distinguish them. |
| Readout family | `H`, `H X H†`, and `H Y F†` are functions of retained frames; their generated spans, coefficient actions and dimensions are calculated. | A theorem that one of these families is the physically selected matter observable, or that the chosen family exhausts all observables. |
| Scalar versus covariant value action | A matrix/vector observable transforms covariantly; scalar coefficients transform by inverse pullback, hence the dual representation. For rectangular values the covering-circle weight is `-1`; for their scalar coefficient dual it is `+1`. For H columns the value weight is `+2` and coefficient weight `-2`; scalar conjugation cancels for adjoint observables. | Treating covariant values and scalar coefficient functions as the same representation without a proved identification. Frame SU(2) covariance alone is not spacetime spin. |
| Selected phase seeds | Explicit matrices select one seed at each of `-1,i,-i` for existence of equivalent copies. | Canonical uniqueness or exactly three copies. The full rectangular coefficient envelope has six independent six-dimensional copies, distributed `2,1,2,1` in phase order `(1,i,-1,-i)`. |
| Determinant convention and charge normalization | The dual-frame conversion, kernel order six, and weight congruence are proved. `normalizedWeight k=k/6` is the stated normalization. | Selection of a preferred charge representative or an electromagnetic observable. |

The positive construction entry point is
[`ModePhaseMatter.lean`](../Particles/ModePhaseMatter.lean). Its source closure
excludes `PhaseMatterObstruction`, `MatterConstantQuotient`, `GenerationAudit`,
and the other arithmetic/counterexample audit modules, except that
`ChargeArithmetic` is imported for its `centralCongruence` definition. That
import does not use `chosenTexture`, the table size, or either trace ratio.
`QuarterTurnEigenframe` supplies the neutral calculated eigenframe needed by
both positive and quotient developments. The current concrete-discharge modules intentionally consume the generic
root, determinant, scalar-descent and comparison lemmas after proving their
inputs. `RadialSelection` supplies the actual characteristic restriction;
`ConcretePremiseDischarge` supplies typed/selected data and an explicit readout.
`KernelDepthReadout` consumes the exact exponential identity. None of these
imports changes the existing `ModePhaseMatter` construction-only closure.
The compiled type/body reference inventory is the authoritative use graph.

## 4. Existing upstream bridges and their exact scope

All frozen DRK links below now resolve inside the standalone package and match
the October 23 reduced baseline. Wider research references in the next section
are not imported premises or authorities for this baseline's scope.

| Source / theorem | What is proved and connected | Remaining boundary |
|---|---|---|
| [`ActualGeneratedCarrier`](../Drk/Papers/NoFreeParameters/ActualGeneratedCarrier.lean) | Actual constructor output implies unitarity, scalar quadratic and full pair span. `DRKConstructionBridge.actual_family_output` identifies that event and `actual_return_certificates` supplies the packet certificates. | The same constructor/output is used; no arbitrary matrix is substituted. |
| [`ConstructedSelection`](../Drk/Papers/NoFreeParameters/ConstructedSelection.lean) | Exact dimension selection for the specified unit-anchor, trace-balanced family; exposed by `family_admission_iff_dimension_two`. | The family conditions remain explicit. This is not all arbitrary abstract closure laws. |
| [`SelectedGeneratorIdentification`](../Drk/Papers/NoFreeParameters/SelectedGeneratorIdentification.lean) | `selected_actual_identification` supplies unit/trace certificates for the existing state, recovers its phase, and identifies its generator, cubic kernel and finite section evaluations. | An actual-state bridge does not turn the already fixed `Fin 2` type into a new universal dimension-selection proof. |
| [`CompactReproductiveClosure`](../Drk/Papers/NoFreeParameters/CompactReproductiveClosure.lean) | `compact_actual_history` supplies the unique full specified history and matrix certificates at every event. | The existing admitted domain is preserved and witnessed, not silently weakened. |
| [`GeneratedSectionPresentations`](../Drk/Papers/NoFreeParameters/GeneratedSectionPresentations.lean) and [`CompactReproductiveHilbert`](../Drk/Papers/NoFreeParameters/CompactReproductiveHilbert.lean) | Full evaluated presentation and kernel-metric section transport are tied to the actual packet successor. | No independent realization or unitarity assumption is requested at the concrete endpoints. |

The older `EvaluatedConstruction`/`GeneratedConstructionIdentification` interfaces
are not in the clean reduced baseline or the particle package. They are not
counted as imported particle premises. The complete four-family exclusion tree
is not copied merely to claim an expanded particle conclusion.

### 4.1 Actual radial operators and scalar readouts

| Source / theorem | Existing result | What remains to be derived or identified |
|---|---|---|
| Frozen [`NativeRadialSymbol.radialCasimir_matrix`](../HilbertPolya/NativeRadialSymbol.lean) | The four-dimensional matrix is the differential action on the actual radial symbol jets. `radial_eigen_intertwining` and `radial_eigenvectors_det_ne_zero` give an invertible eigenbasis with values `0,3,8,15`. | This is a source-faithful radial operator, not the arbitrary `GenerationAudit.diagonalDepth`. |
| Same file: `compactRate_square`, `compactRate_intertwining`, `compactRate_weighted_adjoint` | The same compact rate satisfies `4 R²-I=C`, has rates `1/2,1,3/2,2`, and is self-adjoint in the explicit positive rank metric `diag(1,2,3,4)`. | Self-adjointness is established for this operator and metric. It does not follow merely from unitarity of another return. **C has three positive channels; R has four positive rates.** |
| Restriction to `range C` | `RadialSelection` now proves the intrinsic three-dimensional restriction, inherited positive metric, characteristic polynomial `(x-3)(x-8)(x-15)`, positive simple roots and one-dimensional eigenspaces. | Equality to a different physical lock `N`, physical admissibility, generation labels, and mass remain separate. |
| Frozen [`DualFaceScaleIdentification.kernelScaleGenerator_compactGraph`, `compactGraph_eq_kernelScaleJet`](../HilbertPolya/DualFaceScaleIdentification.lean) | The actual compact rate intertwines the existing response generator on an injective graph; entire normalized first-order jets, including the second component, are identified. | Now connected to the same actual positive restriction by `RadialResponseBridge`, including injectivity and entire normalized jets. The jet identification is not a physical mass interpretation. |
| Live [`HyperbolicBoost.raw_kernel_origin`, `vacuum_readout`](../../../Drk/Papers/NoFreeParameters/HyperbolicBoost.lean) | Actual noncompact boost readouts are `cosh(t)^6` and `cosh(t)^(-3)` in their stated chart/section conventions. | This wider research boost module is not imported. `KernelDepthReadout` instead proves the diagonal-kernel identity and positive square-root readout directly from the retained October 23 kernel on its explicit `tanh(r/2)` curve. The source's own comment limits a matrix-coefficient interpretation to an RKHS realization with the corresponding reproducing convention. No physical mass scale or mass operator is thereby supplied. |
| Live [`NoncompactChristoffelDarboux.boundary_root_derivative_ne_zero`, `boundary_root_casimir_derivative_ne_zero`](../../hilbert-polya/HilbertPolya/NoncompactChristoffelDarboux.lean) | Simplicity of roots of the actual finite endpoint readout follows from the confluent identity and positive normalized rank norm. The hypothesis is that the actual `projectorResponse μ (N+1)` vanishes. | This is a different noncompact operator/readout with variable truncation. It cannot certify three compact radial channels or a physical generation count without an explicit bridge. |
| Live [`NoncompactBoundaryZeros.negative_region_of_projectorResponse_zero`](../../hilbert-polya/HilbertPolya/NoncompactBoundaryZeros.lean), [`CompletedReadoutBridge.spectral_zero_of_projectorResponse_zero`](../../hilbert-polya/HilbertPolya/CompletedReadoutBridge.lean) | Native recurrence normalization, weak matching and Hardy energy supply nonvanishing/positivity and real Casimir endpoint values below `-1`. | These values differ from compact `0,3,8,15`. Neither positivity nor endpoint results select truncation `N=2` or three generations. |
| Live [`DeformedResponsePolynomial.eval_responsePolynomial`, `natDegree_responsePolynomial`](../../hilbert-polya/HilbertPolya/DeformedResponsePolynomial.lean) | Polynomial evaluation is exactly the recurrence; nonzero stiffness gives degree `d`. The native stiffness `s(d)=d+3` is identified by `DeformedProjectorHardy.deformedResponse_native`. | Native nonvanishing can be discharged; choosing `d=3` remains a truncation choice unless the same carrier selects it. |
| Live [`PositiveStiffnessEnergy.deformedDifferenceEnergy_pos_of_pos_on`, `real_negative_of_deformedResponse_zero_of_pos_on`](../../hilbert-polya/HilbertPolya/PositiveStiffnessEnergy.lean) | Positivity theorems explicitly concern the finite recurrence edge weights. | Generic positive stiffness gives negative roots, not automatically the stronger native `<-1` bound or arbitrary simplicity. `UnconditionalStiffnessHardy` separates these claims with counterexamples. |
| Live [`ActualLeviPhaseEnergy.entering_pair_phase_energy`](../../../Drk/Papers/NoFreeParameters/ActualLeviPhaseEnergy.lean), [`ActualKernelChernJet.actual_angular_connection_nonzero`](../../../Drk/Papers/NoFreeParameters/ActualKernelChernJet.lean) | Actual admitted events have calculated nonzero phase coefficients, including `-6/5` and `-2`; actual phase-successor vector nonzeroness is also proved upstream. | No cited theorem equates these with `ResponseAlgebra.c2` or `ParityAudit.a`, or derives the proposed Schur block or `base±a` thresholds. Substituting an unrelated nonzero number would not discharge the same-object obligation. |

No physical mass-shell operator, dimensional mass scale, or theorem identifying
these radial values or vacuum readouts with physical masses was found in the
inspected sources. This records the searched construction's current boundary;
it is not a theorem that no such source-faithful identification can be made.

## 5. Arithmetic results and supplied tables

These definitions and numerical checks contain substantive choices even when
their theorems have no proposition hypotheses.

| Source | Supplied expression / choice | Proven arithmetic and unresolved identification |
|---|---|---|
| `GenerationAudit` | `diag(a,b,c)`, the cubic `(x-a)(x-b)(x-c)`, and the example `1,1,2` | Exact characteristic and root identities, and an invertible repeated-eigenvalue counterexample. The example is not asserted to be an actual DRK depth operator. |
| `DepthLaw` | `depth(r)=3 log(cosh(r/2))`, `massWeight=exp(depth)` | Proves `massWeight=cosh(r/2)^3`, `depth(0)=0`, `massWeight(0)=1`. The factor three, conversion `r/2`, and name “mass” do not themselves identify a physical observable. |
| `ResponseAlgebra` | Independent real parameters called `omega2`, `mu2`, `c2`; a displayed quadratic polynomial and `theta²-phase²` | Polynomial expansion, null-line factorization, reflection identity, and a decoupling counterexample are exact. No actual block matrix, coupling norm, spacetime metric, or continuation map is thereby selected. |
| `ParityAudit` | Rank-two complex `-I`, conjugation tested on `1`, and thresholds `base±a` | `det(-I₂)=1` and conjugation is not scalar `-1`. Naming a sign “spinor” does not construct a Lorentz/spin representation. |
| `ColorCasimir` | `(p²+q²+pq+3p+3q)/3` with natural labels, followed by multiplier `3/4` | Values `4/3,4/3,3` and lower bounds are proved for that polynomial. Representation Casimir, chosen normalization, kernel Hessian and physical threshold correspondence remain separate. |
| `ParameterAudit` | Substitute `8/3` into four prescribed rational formulas | `crossover_at_boundary` is arithmetic, not a limiting or bifurcation theorem. |
| `ParameterAudit.mixing_substitution` | Substitute `s=3/16` into `4s(1-s)/(1-2s)^2` | The value is `39/25`, unequal to `(5/4)^2`. No physical mixing angle is identified. |
| `ChargeArithmetic.charge`, `chosenTexture` | `(-2t+3w+3k)/6` and the explicit texture `w=2t-1` | `four_chosen_charges` supplies `t=0,1` and `k=±1` to obtain the listed charges. No construction rule selects that texture. `texture_changes_charge` records its dependence. |
| `ChargeArithmetic.centralCongruence` | `(n-2t+3w) % 6 = 0` | This definition is genuinely connected to the constructed kernel by `ChargeDescent.centralCongruence_iff`, `normalized_central_congruence`, and `TensorCharge.weighted_descent`. Shifting by six preserves it, so it does not pick a representative. |
| `ChargeArithmetic.multiplet_size` | The row sizes `3×2,3×1,3×1,1×2,1×1` appear literally | Their sum is 15. This theorem does not derive that list from modes. |
| `charge_square_trace`, `paper_trace_ratio`, `all_doublets_trace_ratio` | Specified charges, multiplicities and numerator conventions | The displayed values `8/3`, `3/16`, and `3/4` are arithmetic. The last two use different stated numerator sums. No same-carrier pair of actual operators or physical coupling/mixing interpretation is proved here. |

`GenerationAudit`, `DepthLaw`, `ResponseAlgebra`, `ParityAudit`, `ColorCasimir`,
and `ParameterAudit` are outside the positive observable construction's import
closure. The concrete radial-root and kernel-depth applications are now proved; the
remaining response/threshold/Casimir formulas have no identified application. `ChargeArithmetic` enters through `ChargeDescent`, but
its used item is the central congruence definition; neither `chosenTexture`,
the supplied size 15, nor the trace ratios is a premise of the positive
representation construction. `MatterWeights.weight_descent` separately
supplies the actual section-block weights `-3d`.

## 6. Ordered progress and remaining obligations

1. **Completed:** intrinsic positive radial range, dimension three, positive
   inherited metric, actual characteristic polynomial and simple positive roots.
2. **Completed:** missing October 23 selection/identification and recursive
   closure proof closure, with exact constructor and actual-mode bridges.
3. **Completed:** actual compact radial graph, first-order generator intertwining,
   and equality of normalized response jets on that same positive range.
4. **Completed as a kernel readout:** exponential depth equals the positive
   square root of the actual noncompact kernel diagonal on the explicit curve.
   No imported boost module, free mass normalization, or physical mass premise.
5. **Completed:** typed determinant lock, generated sixth roots, actual comparison
   ratio and covariance, selected seed and phase arithmetic specializations.
6. **Completed for origin evaluation:** concrete irreducibility/nontriviality,
   invariant readout and positive-block vanishing. An intended physical boundary
   readout still needs to be identified with this or another calculated map.
7. **Remaining:** derive the paper's actual Schur/mixed block, coupling,
   denominator and threshold formula, and the normalized color Casimir operator.
   Do not assign unrelated geometric coefficients to their scalar parameters.
8. **Remaining:** source-derived physical mass, matter/charge selection, spin and
   generation identification. Positive channels, phase-labelled observable
   copies, and physical generations are distinct propositions.

See [DRK_PREMISE_DISCHARGE.md](DRK_PREMISE_DISCHARGE.md) for every original
condition and its current concrete discharge or precise remaining boundary.
