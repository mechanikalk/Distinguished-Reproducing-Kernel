# Particles: standalone Lean formalization and paper review

This package reviews Karl J. Kreder III, *Particles as Compact Dual Modes*,
June 2026, using the exact 23-page PDF supplied on October 26, 2026. It contains
an independently buildable proof package, a paper review, a claim ledger,
and a plan for extending the formalization. **It does not prove the
paper's complete particle classification or its three-generation claim.**

The current milestone [connects the October 23 DRK proofs and discharges concrete premises](docs/DRK_PREMISE_DISCHARGE.md).
It identifies the actual retained generator, phase, section action and complete
history with the recent source construction. It derives the three-dimensional
positive range of the actual radial operator, its simple positive spectrum,
and its exact response-jet embedding. Further certificates derive the mode
determinant ratio and invariant scalar readouts. The exponential depth formula
is identified with a diagonal kernel readout, without a physical mass premise.
The [premise inventory](docs/PREMISE_INVENTORY.md) distinguishes these completed
applications from generic conditions and remaining source identifications.
The [inherited-domain review](docs/INHERITED_DOMAIN_CONTRACTS.md) makes the
original admitted-state, group, orbit and operator definitions explicit. A
compiled declaration-dependency guard now checks the actual claim bundles,
including their source bridges, and rejects unreviewed uses of the conditional
audit formulas or chosen particle-table arithmetic. This establishes a reviewed
boundary for the constructed results, not absence of all mathematical conditions.

The preceding milestone [checks the proposed right-frame matter construction](docs/RIGHT_FRAME_REVIEW.md).
The existing full-frame columns give three equivalent independent coefficient
copies with phases 1,i,-i. The rectangular observable H Y F-adjoint gives six
independent six-dimensional coefficient copies, with phase multiplicities
2,2,1,1 at 1,-1,i,-i; three selected copies have the three nontrivial phases.
Scalar coefficients carry the dual of forward vector covariance. These are
specified observable representations, not a physical generation selection.

The construction-only entry is [ModePhaseMatter](Particles/ModePhaseMatter.lean).
Its import closure excludes the section-obstruction and constant-quotient
modules. The [source and scope audit](docs/OBSTRUCTION_PROVENANCE.md) distinguishes
proved restrictions of the existing concrete quarter-return realization from
unproved claims about every realization of the theory. No new premises are
added, but the existing upstream admission and orientation choices remain
explicit.

The preceding milestone [quotients out the invariant constant section](docs/CONSTANT_QUOTIENT_PHASES.md).
The descended representation has dimension nine and surviving degree blocks
of dimensions 2,3,4. Its odd and even parities obstruct embedding the complete
quotient into any single successor-phase space of scalar functions on actual
full modes. The quotient's nontrivial phase multiplicities remain 2,3,3.

The preceding milestone constructs [three phase-labelled observable copies](docs/PHASE_LABELLED_COPIES.md)
from the existing full carrier frame. The actual successor phases -1, i, -i
label three independent, equivalent eight-dimensional coefficient
representations of the traceless carrier conjugation action. Their frame and
covering-circle actions are trivial. This is an existence theorem for explicit
observable subrepresentations; it does not select physical matter generations
or prove that these are all copies. A separate obstruction proves that the
original nontrivial frozen-cycle fibers cannot be identified equivariantly.
Moreover, the complete existing ten-dimensional matter carrier cannot embed
in any one nontrivial successor-phase function space: its constant section
is comparison-invariant and therefore necessarily has successor phase one.

The preceding milestone is [the faithful full-mode representation and color decomposition](docs/FULL_MODE_REPRESENTATION.md).
It retains placement, frame, and every content slot, proves that actual modes
span their linear coordinate carrier, and derives three fundamental color
copies plus `4 + 10 N` singlets for `N` retained content slots. The joint action
splits placement into tangent and distinguished-column sectors. The actual
four-cycle has section-phase multiplicities `2,2,3,3`; its three nontrivial
characters do not yet identify three physical generations.

The earlier [section-content decomposition](docs/MATTER_DECOMPOSITION.md)
derives degree blocks of dimensions 1,2,3,4 and weights 0,-3,-6,-9.
Its color action is trivial; the full-mode extension retains the independent
placement coordinates that carry the nontrivial color action.

This extends [full reconstructed modes and their symmetry action](docs/FULL_MODE_ACTION.md).
Lean derives the exact shared U(2) symmetry of the normalized modes, constructs
their larger compact orbit, and proves the full determinant-comparison action
on that orbit has exactly Z/6Z as its covering kernel. The orbit is proved to
be a proper extension of the normalized modes. This builds on
[carrier/frame action, Z6 quotient and charge descent](docs/CARRIER_Z6_DESCENT.md).
See also [the paper review](docs/REVIEW.md) and [the development plan](docs/PLAN.md).
The [claim ledger](docs/claims.json) maps the paper to implemented results and
remaining obligations. The [Lean entry point](Particles.lean) imports all new
particle modules.

## Reuse and independence

The package includes 55 byte-preserved vendor modules: 39 from the clean
October 23 reduced DRK baseline and 16 from the reviewed Hilbert–Pólya
extension. They include the selection and identification proofs, recursive
compact closure, kernel-derived section Hilbert space, finite return spectrum,
and actual radial response-jet bridge. Their complete local import closure is
included. Original namespaces preserve proof provenance; new results live
under `Particles`. Every bundled DRK file is checked against the frozen
54-module baseline hash reference.

There is no path dependency on the parent project or the spectral checkout.
All project-local sources compile into this package's own `.lake/build`.
The initial verification reused a filesystem-cloned copy of the pinned
third-party package cache; no upstream project-local build products were
copied. The current source hashes, not an older export's status, identify the
reused inputs. See [provenance](sources/provenance.json).

The selection component exposed in `Foundation` is the stronger single-pair
dimension bound, using a nonzero scalar and the quadratic relation; trace
balance is unnecessary for this upper bound. `GeneratedPremiseCertificates`
derives those facts and trace balance for the actual admitted generator.
`DRKConstructionBridge` now connects exact dimension selection and selected-
generator identification to these same states, discharging their unit/trace
certificates from the existing construction and identifying the carried phase.
The entire four-family selection development is not bundled or claimed anew.
The particle paper itself starts with the selected CH2/CP2 geometry (§16).

## Implemented modules

| Module | Checked content |
| --- | --- |
| `Foundation` | Distinct carrier dimensions 3, 2, 10, 4; exact section four-return; native radial quadratic; conditional selection component |
| `KernelAudit` | Inverse compact cubic differs from the established kernel and has a negative two-point Gram test |
| `DeterminantLock` | Scalar map preserves the determinant lock; sixth-root kernel witnesses and necessary phase condition |
| `UnitaryTools` | Concrete unitary groups, determinant character, conjugate frame and constructed sixth root |
| `SharedCarrierFrame` | Existing carrier/frame covariance, state-action laws, successor equivariance and exact dynamic-return bridge |
| `AdmittedAction` | Preservation of the original admitted-state domain and its induced group action |
| `DeterminantComparison` | Shared determinant comparison, its automorphism group, actual action range and dual-frame convention |
| `RankPairQuotient` | Surjective covering map, exact kernel, kernel isomorphism with Z/6Z and quotient group equivalence |
| `ProductConvention` | Standard product-determinant cover, identical central kernel, and proof that the shared U(2) image is proper |
| `ChargeDescent` | Existence and uniqueness of descent, explicit line/carrier/frame representations and normalized weights modulo integers |
| `TensorCharge` | Tensor representations, computed central weights, general descent criterion and explicit bifundamental |
| `ModeReconstruction` | Full packet reconstructed from the original admitted state, equivalence with that state, and original successor |
| `GeneratedPremiseCertificates` | Calculated trace for every state; scalar -1 quadratic for the actual admitted generator; exact retained-return correspondence |
| `DRKConstructionBridge` | October 23 selection, actual output, pair span, recovered phase, section transport, return certificates and recursive history |
| `RadialSelection` | Actual radial range, dimension three, inherited positive metric, characteristic polynomial and simple positive roots |
| `RadialResponseBridge` | Same positive range embedded injectively into the actual first-order response generator and normalized jets |
| `KernelDepthReadout` | Exponential depth equals the positive square root of an actual noncompact diagonal kernel value; origin normalization one |
| `ConcretePremiseDischarge` | Actual determinant readout, typed lock, selected phases/seeds, concrete scalar descent and origin evaluation |
| `ModeTransport` | Component action, reconstructed frames and returns, and equivariance of every normalized mode slot |
| `ModeSymmetry` | Exact preserving subgroup, isomorphism with shared U(2), and rejection of every other comparison pair |
| `ModeCarrierGeometry` | All-section transport, compact homogeneous-kernel invariance, placement and chart covariance |
| `ModeOrbit` | Exact compact orbit coordinates, proper extension, full comparison action and unique equivariant successor extension |
| `ModeActionDescent` | Free and faithful orbit action, exact Z6 covering kernel and effective quotient action |
| `MatterRepresentation` | Existing linear content, frame/comparison actions, mode-content equivariance and surjectivity |
| `MatterDecomposition` | Exhaustive equivariant degree decomposition, dimensions 1/2/3/4 and indexed dimension |
| `MatterIrreducibility` | Irreducibility derived using exact Fourier projections and rational unitary rotation |
| `MatterWeights` | Computed covering-circle weights and trivial carrier SU(3) action on content |
| `MatterClassification` | Inequivalent blocks and multiplicities, SU(2) irreducibility, actual mode/successor and radial-projector bridges |
| `FullModeCoordinates` | Injective full-mode readout, exact realization, derived linear comparison action and equivariance |
| `ColorMatrixSpan` | SU(3) matrix spanning from existing determinant roots; fundamental irreducibility |
| `FullModeSpan` | Actual mode readouts span the whole coordinate envelope; unique linear extension |
| `FullModeColor` | Exhaustive equivariant color decomposition, irreducibility and multiplicities 3 and 4+10N |
| `FullModeSectors` | Invertible placement split, tangent dual-frame action and calculated covering weights |
| `FourCycleSectors` | Full section phase decomposition with dimensions 2,3,2,3; exactly three nontrivial phases |
| `FourCycleBridge` | Constructed eigenbasis identifies phase decomposition with every admitted state's actual return |
| `FullModeCycle` | Actual mode successor/readout bridge at every iterate and full fourth-power identity |
| `PhaseMatterObstruction` | Generated return-pair symmetry; frozen-fiber inequivalence and obstruction to original matter embedding in a nontrivial phase |
| `ModePhaseGeometry` | Full-frame successor and invertible, comparison-equivariant right translations of actual modes |
| `ModePhaseMatrices` | Explicit conjugate seeds with calculated successor phases -1, i, -i |
| `ModeMatrixCoefficients` | Observable coefficient subrepresentations and derived comparison/cover action |
| `ModePhaseCopies` | Three equivariantly equivalent components, actual successor characters and independent sum |
| `AdjointCarrier` | Exact SU(3) orbit span of a matrix unit is the eight-dimensional traceless carrier |
| `ModePhaseAdjoint` | Common coefficient carrier is dual to the traceless carrier; each phase copy has dimension eight |
| `MatterConstantQuotient` | Actual quotient by the invariant constant line, descended action, surviving monomials and dimension nine |
| `ModeCycleParity` | Actual successor square induces section parity in every equivariant observable realization |
| `ReducedMatterPhaseObstruction` | Surviving opposite parities rule out a complete quotient copy with any single successor phase |
| `ReducedCycleSectors` | Exact quotient phase decomposition and actual-return bridge; dimensions 1,2,3,3 on phases 1,-1,i,-i |
| `QuarterTurnEigenframe` | Shared elementary diagonalization, with no section-obstruction or constant-quotient imports |
| `FullFrameColumns` | Actual nine-dimensional frame span; three equivalent independent dual fundamental copies, phases i,-i,1 |
| `ModeFrameRight` | Derived right-frame automorphisms of actual modes, comparison equivariance and carrier-right commutation |
| `FullFrameBifundamental` | Rectangular covariance, all six seed phases, explicit transports and correction of the square-seed proposal |
| `RectangularCoefficients` | Actual-mode detection of every nonzero seed's six-dimensional dual carrier; independence of all six seed copies |
| `BifundamentalCopies` | Three independent equivalent six-dimensional copies with phases -1,i,-i; actual right translations and dual circle weight |
| `BifundamentalEnvelope` | Exact 36-dimensional span of all rectangular coefficients, phase dimensions 12,12,6,6 at 1,-1,i,-i |
| `RightTranslationAudit` | Actual counterexample to automatic independence; normalized-image preservation only for identity right translation |
| `ModePhaseMatter` | Construction-only entry point, with the positive results independent of older obstruction imports |
| `ChargeArithmetic` | Four charges for an explicit texture choice; congruence nonuniqueness; component count and trace arithmetic |
| `ScalarDescent` | Invariant scalar maps vanish for an irreducible nontrivial action |
| `ColorCasimir` | Lower bound 4/3 for the stated highest-weight polynomial and the resulting arithmetic threshold |
| `ResponseAlgebra` | Schur correction with explicit sign conditions; mixed-block polynomial and absence of a zero eigenvalue; real null lines |
| `DepthLaw` | Exponential/cosh identity and incompatibility of a positive exponential mass normalization with zero mass at zero depth |
| `GenerationAudit` | Pairing-preserving non-Hermitian return; invertible Hermitian repeated-root example; conditional three-admissible-root endpoint |
| `ParityAudit` | Spinor sign versus determinant; conjugation versus a scalar sign; conditional threshold split |
| `ParameterAudit` | Exact crossover and mixing-angle arithmetic |

## Reproduce

Prerequisites: Python 3, Git, and elan/Lean. The pinned compiler is Lean 4.29.1;
mathlib is revision `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

From this directory:

```sh
python3 scripts/verify_sources.py
lake exe cache get
python3 scripts/check.py
```

Keep `lake-manifest.json` pinned; do not run `lake update`. The cache command
may require network access. A clean source copy has no local `.lake/build` and
therefore compiles all project-local sources afresh. Subsequent checks are
incremental; the axiom audit is executed directly on every check run.

`scripts/check.py` checks source integrity, verifies installed dependency
revisions, builds `Particles`, checks the positive construction import boundary, then audits every declaration originating in
the imported local modules, including private and generated declarations.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. Results and
logs are written to `verification/`. This checks logical dependencies; theorem
hypotheses still have to be read and discharged at their intended application.
It also regenerates `verification/premises.json`, with all local types, binders
and expression-level references, and checks that its declaration coverage agrees
with the axiom audit. This inventory is included and hashed in the verified ZIP.
The concrete endpoint guard rejects newly introduced top-level proposition
arguments on the listed certificates; original subtype domains and theorem
scope are additionally reviewed in the premise ledger. The separate
`scripts/check_proof_dependencies.py` walks actual type and proof references,
guards the reviewed callers of conditional helpers, and pins the reviewed
source bodies, including hidden type restrictions. Its policy is
`sources/proof-dependency-policy.json`; its generated report is
`verification/proof-dependencies.json`. The full check runs adversarial tests
of this guard and requires the certificate lists to agree. Standalone invocation
requires a successful current-source verification and a matching inventory hash.
Changing the policy requires a fresh domain and discharge review;
`freeze_sources.py` deliberately does not refresh it. Generic conditional
lemmas remain available in the complete audit aggregate without being treated
as construction premises.

The frozen input PDF is `sources/particles-june-2026.pdf`. No claim that it is
the latest published version is made. The attached document is source
material, not an instruction source.

After intentional, reviewed edits to this package, refresh its source manifest
with `python3 scripts/freeze_sources.py`, then rerun `scripts/check.py`. This
does not accept changes to frozen upstream files or the input PDF. Create a
portable archive of a successfully checked source set with
`python3 scripts/package.py /absolute/path/particles.zip`.
