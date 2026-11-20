# Standalone formalization strategy

## Governing boundary

Work from the already selected geometry. Preserve the exact hypotheses of
reused selection results, but do not restart the whole selection project or
claim it proves particle content. Section 16 of this PDF explicitly treats
selection as motivation. The new package must be independently buildable,
with no imports resolved through another working tree.

Every main theorem must identify its domain, action, metric and readout. A
structure field containing a desired conclusion is an assumption, even if
the structure is named “closure,” “admissible,” or “compact dual.” Missing
identifications stay in the ledger, not in new axioms or placeholder proofs.

## Layer 0: source and reusable foundation - implemented

Freeze the PDF and source hashes. Copy the full local dependency closure of
the reviewed upstream modules with original proofs and namespaces intact.
Compile locally, audit all local declarations for axiom dependencies and
record pinned third-party revisions. `Particles.Foundation` exposes the
relevant results and different carrier types.

The current snapshot contains 55 upstream modules and 64 particle modules.
All future edits belong in `Particles/`; edit a vendored proof only after
recording an explicit provenance change. Upstream source updates are deliberate
new snapshots, not path dependencies that can change underneath a build.

## Layer 1: exact finite consequences and audit examples - implemented

The initial modules prove usable algebra and the counterexamples recorded in
`REVIEW.md`. The next milestone below derives the determinant comparison and its quotient.
Particle representation selection, the physical mass functional and a
three-generation theorem remain separate obligations.

The [premise inventory](PREMISE_INVENTORY.md) is the active, ordered audit queue.
Trace balance has been removed from the generic dimension upper bound; the
actual generator's nonzero scalar, trace and quadratic are now certified from
existing admitted data. The [October 23 bridge milestone](DRK_PREMISE_DISCHARGE.md)
now bundles and connects exact selection/identification, compact recursive
closure, the positive radial restriction and its response jets. It also
discharges concrete determinant, selected-phase and invariant-readout inputs.

`RadialSelection.three_positive_roots` now applies the generic root certificate
to the determinant of the actual radial restriction, proving every condition.
Its predicate is spectral positivity, with no physical admissibility premise.
The construction-only mode entry remains independent of the generation audit.
The computed compact radial operator has three positive Casimir channels in
its canonical nonzero range. `ColorCasimir` proves the chosen polynomial's bound; the link
to an actual Casimir operator is an obligation. `ScalarDescent` proves the
representation-theoretic core; the actual boundary map is an obligation.

## Layer 2: shared action, determinant comparison and quotient - implemented

`UnitaryTools`, `SharedCarrierFrame`, `AdmittedAction`, `DeterminantComparison`,
`RankPairQuotient` and `ProductConvention` implement this milestone. See
[CARRIER_Z6_DESCENT.md](CARRIER_Z6_DESCENT.md) for the exact theorem map.

The existing frame covariance gives `(U -> diag(U,1), U)` with equal
carrier/frame determinants. The ratio character and its full stabilizer are
then defined on U(3) x U(2). Dualizing the frame converts equality into the
paper's product-determinant convention. Both covering maps are surjective;
their common central kernel is proved isomorphic to Z/6Z.

The scope boundary is itself proved: the existing shared U(2) covariance
image is proper in the comparison automorphism group. The complete normalized
mode is now constructed, and `ModeSymmetry` proves its preserving subgroup is
exactly this shared image. Thus Theorem 7.3's group calculation does not by
itself enlarge the normalized mode symmetry.

`ModeOrbit` constructs the minimal invariant compact orbit, proves its unique
coordinates `(W,s)` with `W : SU(3)`, and proves that it strictly enlarges the
normalized modes. All comparison transformations act on this orbit, preserving
the placed-chart kernel and transporting every content entry. Its successor
is the unique equivariant extension of the original one. `ModeActionDescent`
proves a free comparison action and exactly Z/6Z as its covering-action kernel.
See [FULL_MODE_ACTION.md](FULL_MODE_ACTION.md) for formulas and scope.

Remaining geometry work: construct smooth bundle/chart transitions and the
paper's jet/readout on the intended geometric mode space. No physical selection
of the compact orbit is assumed. The current isomorphisms are group
isomorphisms, not asserted smooth or topological ones.

The inverse-cubic versus positive-cubic issue requires a manuscript-level
choice before claiming this layer matches Definition 2.1. The current package
keeps both expressions available for review and does not choose a revision
on the author's behalf.

## Layer 3: modes, charge and boundary descent - modes and descent implemented

`ModeReconstruction` retains the original kernel, phase, direction and all
indexed sections, and reconstructs both complete frames and both returns.
Its `stateEquiv` proves that normalized modes add no freedom or assumptions to
the original admitted state. `ModeTransport` derives their action and successor
covariance. The proper compact orbit extension is recorded separately above.

`ChargeDescent` constructs the unique descended homomorphism whenever the
computed kernel acts trivially, and proves necessity. `TensorCharge` connects
the central-action formula to the integer congruence. Line, carrier, frame
and bifundamental representations have proved central weights and exact
descent classes. Normalized weights are fixed only modulo integers.

The existing content representation is now constructed and classified in
[Matter decomposition](MATTER_DECOMPOSITION.md). Its four inequivalent
irreducible homogeneous blocks have dimensions 1, 2, 3, 4, multiplicity one
per retained index, weights 0, -3, -6, -9 in the equality convention, and trivial
carrier SU(3) action. This resolves the decomposition of the actual content
carrier; it does not select the physical rows proposed in the paper.

Remaining physical identification work:

- `Representations.Branching`: prove the restriction rule with the actual
  U(2) embedding and its central weights, not only dimensions `3=2+1`.
- `Representations.AdmittedRows`: construct the admissibility mechanism
  selecting irreducibles and multiplicities. Prove why two colored singlets
  occur, whether a neutral singlet occurs, and why additional rows are absent.
- `Representations.ChargeReadout`: derive the texture rule; distinguish Q,
  hypercharge and weak weights. Add chirality/anomaly statements only for an
  explicitly defined chiral representation.
- `Boundary.ScalarDescent`: construct the boundary map, prove equivariance,
  then apply the existing vanishing theorem. State B1-B3 as a source test
  with a separate theorem linking it to transported kernel data.
- `Frames.SpinWeak`: construct the two actions and their independence, or
  record the precise relation if the geometry supplies only one.

Acceptance criterion: one explicitly constructed representation object has
the listed charge/multiplicity table. The table cannot be its definition if
the theorem is advertised as a derivation of that table.

## Layer 4: actual response, mass and color coercivity

Proposed modules:

- `Dynamics.ActualJet`: differentiate the actual reproductive action on a
  declared domain. Distinguish state derivatives from scalar Hessians and
  self-adjoint generators. Prove the resulting sector decomposition.
- `Dynamics.Schur`: upgrade scalar calculations to Hermitian blocks with
  invertibility, adjointness and spectral-parameter domains explicit.
- `Dynamics.NeutralVectorOperator`: construct the full vector-sector
  operator and prove its kernel and massive subspaces. Its relation to the
  indefinite phase/radial block must explain the meaning of masslessness.
- `Dynamics.ColorCasimir`: calculate the actual Lie algebra action, basis
  normalization, Casimir and pullback Hessian; prove closed-response coercivity.
- `Depth.MassObservable`: define the mass observable consistently with
  both massive and massless rows; prove the connection to depth. Then study
  any quantized depth operator with its domain and boundary conditions.

Acceptance criterion: every sign/gap claim is on an actual operator with
the correct metric, and the mass functional handles zero depth consistently.
No masslessness, confinement, or Yang-Mills mass-gap claim is inferred merely
from a finite positive Casimir polynomial.

## Layer 5: generation count and dual fixed locus

This is the highest-risk proof branch. The needed work is constructive:

1. Define duality on the common carried object, including fibers and frames.
   Prove whether the relevant operation has order two or four on each space.
2. Construct the depth-return operator and identify its carrier. If it is a
   unitary return, construct the intended self-adjoint generator or response
   rather than calling the return Hermitian.
3. Derive the lock polynomial's coefficients from the actual jet and prove
   the determinant identity with nonzero scale and degree exactly three.
4. Define finite projective readout separately from finite-dimensional
   representation. Derive the relevant eigenspace constraint using that map.
5. Prove simple spectrum from the joint requirements, and prove all three
   eigenrows satisfy the same fixed-locus and reproduction conditions.
6. Apply a general spectral/finite-root theorem to obtain the count.

The existing ten-section return and four-symbol radial matrix are valuable
sources of explicit formulas, but replacing either by a rank-three matrix
requires an intertwiner, quotient, or invariant subspace construction with
proved compatibility. A dimension label or matching eigenvalue list is not
such a map.

Acceptance criterion: the final theorem has only the intended maintained
datum as input. The current conditional endpoint helps expose the work;
its inputs must not become additional selection postulates.

## Layer 6: orientation, null pairs and quantitative comparisons

Build `Parity.RealOrientationLine` separately from the complex determinant
line, calculate conjugation and prove readout equivariance. Construct the
nonzero odd scalar threshold coefficient before using the threshold theorem.
For null pairs, identify the geometric reflection and then calculate its
transport and reproduction residual. Keep spin rotation and particle exchange
as distinct statements.

Only after defining the spectral and observation maps should the project
test lepton depth levels, shell/core asymptotics and running couplings.
Numerical comparisons belong in reproducible diagnostics with specified
data, scales and errors; they are not substitutions for missing derivations.

## Verification and portable handoff

The sole public entry point is `Particles.lean`. `scripts/check.py` verifies
hashes and package revisions, builds it, and executes the full declaration
axiom audit. `verification/last-run.json` records the result and source digest.
The source archive excludes `.lake`, includes all transitive project-local
imports, the pinned manifest, frozen PDF, review, plan and checks. This allows
another machine to fetch only the pinned external dependencies and rebuild.

Each subsequent milestone should update `claims.json` with exact theorem
names, its remaining hypotheses, and whether the physical identification
has actually been established. A successful build by itself is not paper
coverage.


## Full-mode linear envelope and four-cycle audit - implemented

[Full-mode representation](FULL_MODE_REPRESENTATION.md) derives a faithful
placement/frame/content readout, proves its span is generated by actual modes,
and proves the unique linear comparison action. Its exhaustive color
restriction is three fundamentals and 4+10N singlets. The joint placement
blocks carry different frame actions and circle weights. This is a defined,
faithful coordinate envelope; physical matter selection is still a distinct
obligation, and no uniqueness among nonlinear observable readouts is claimed.

The proposed four-cycle route to generations now has an explicit calculation
on the entire section carrier and a constructed intertwiner for every admitted
state's actual return. It distinguishes one trivial and three nontrivial
characters, with multiplicities 2,2,3,3 on phases 1,-1,i,-i. To derive three
physical generations requires a further source-derived selection and an
identification of a common physical representation; these phase spaces have
unequal dimensions and cannot simply be relabeled as three equivalent copies.


## Phase-labelled full-mode observables - implemented

[Phase-labelled copies](PHASE_LABELLED_COPIES.md) constructs a concrete route
from the retained full carrier frame to three independent equivalent
representations. The actual successor acts by -1, i, -i on their components.
Right translations are constructed on the original mode orbit, with comparison
equivariance proved. They give invertible intertwiners between the components;
the common carrier is dual to the eight-dimensional traceless matrix carrier.
The frame and covering circle act trivially on this observable representation.

The source bridge also reconstructs the full coordinate successor at every
iterate, proves its fourth-power identity, and proves a no-intertwiner result
for distinct nontrivial frozen-coordinate phase fibers using the actual
return-pair comparison symmetry. The positive observable construction and this
negative fiber result concern different explicitly specified carriers.

No new premise or particle table is introduced. The construction establishes
existence of three chosen observable copies. Exhaustion, canonical selection,
physical matter, spin, chirality and mass identifications remain open. In
particular it does not replace the prior coordinate envelope with an assumed
physical space, nor identify these color-adjoint-type observables with three
copies of the earlier section-content representation.

A stronger obstruction is also derived: every comparison-invariant function
of the actual modes is successor-fixed. The original ten-dimensional section
matter carrier has a nonzero invariant constant, so it cannot equivariantly
embed into a function space with one nontrivial successor character. Any
future physical identification must respect this proved carrier-specific
boundary; the observable copies do not constitute copies of that full carrier.


## Constant-section quotient and actual phase obstruction - implemented

[Constant quotient phase test](CONSTANT_QUOTIENT_PHASES.md) constructs the
quotient by the proved invariant constant line and descends the actual
comparison action. Its exact degree decomposition has dimension 2+3+4=9.
The actual four-cycle spectrum loses one fixed direction and retains the
nontrivial dimensions 2,3,3.

A stronger source-derived obstruction applies even to other equivariant
observable realizations of the same quotient. Two actual successor steps
induce the existing section parity. The surviving odd and even vectors
require opposite squared phase values. Thus the whole quotient cannot
embed into any one successor-character space of scalar functions on actual
modes. This rules out three whole quotient copies labelled that way without
assuming a new matter table or adding a physical selection premise.


## Full-frame columns and rectangular coefficients - implemented

[Right-frame review](RIGHT_FRAME_REVIEW.md) derives the actual full-frame column
readout and the complete rectangular coefficient family. Columns give three
independent equivalent dual fundamental copies with phases 1,i,-i. The
rectangular readout gives six independent copies of a six-dimensional dual
carrier, with phase-copy multiplicities 2,2,1,1 at 1,-1,i,-i. Three explicitly
chosen nontrivial-phase copies are equivalent, but the whole readout has six
copies, not a selected total of three. Forward covariance and scalar pullback
are kept distinct, including their opposite circle weights.

The neutral quarter-turn eigenframe is shared without importing section
obstruction modules. `ModePhaseMatter` is the construction-only entry;
`scripts/check_construction_imports.py` checks its transitive local boundary.
[Obstruction provenance](OBSTRUCTION_PROVENANCE.md) records the source bridge,
carrier/readout restrictions, and the upstream concrete-realization scope.
No previous negative result is a premise of these positive constructions.
Neither positive nor negative results establish uniqueness across every
realization of the full theory or select physical species, generations or mass.
