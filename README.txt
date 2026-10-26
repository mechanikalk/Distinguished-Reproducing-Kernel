HILBERT-POLYA RESEARCH COPY
==========================

This checkout keeps the final paper's Lean sources intact and places research
extensions in HilbertPolya/, with their checks in hp_checks/ and calculations
in notes/. The manuscript and the parent Lean tree are not changed here.

Baseline
--------
Source: output/lean-reduced/2026-10-23-fixed-point-law/source
Commit: d58174362948d287aaf5e491420a15162820ad9b
Branch: codex/hilbert-polya

The baseline contains 54 Drk modules and 38 paper-root checks. Its source
manifest is immutable. The only baseline configuration extension is the
appended HilbertPolya and HilbertPolyaChecks Lake libraries.

Current scope
-------------
The active research starts from the maintained kernels, their evaluated
sections, and the exact carried return. Imported transform-based phase and
scattering identifications have been removed, together with their dependent
checks and notes. In particular, an arithmetic parameter is not assigned to a
boost channel by choosing a Gamma amplitude or shifting its arguments.

The following independent calculations remain:

* The compact cubic's ten actual sections, their feature metric, evaluation
  adjoint, and finite return spectrum.
* The actual kernel-section four-cycle, its Gram matrices, resolvent,
  eigencomponents, coherent packets, and persistent section content.
* Generic two- and four-channel matrix identities, with their entries left
  as arbitrary scalars. Their reciprocal-return and metric conditions are
  calculated without assigning a spectral formula to those entries.
* Full four-slot histories, history projections, changing-frame transport,
  and exact finite coupled return/boost matrices.
* Shifted number energy on those same histories. Its complex-power readout
  remains injective, while an actual compact packet has an exactly zero
  scalar trace and an invertible readout operator. The completed diagonal
  carrier gives a cosine spectral characteristic whose logarithmic
  coefficients are the even values of the zeta readout; the analytic
  calculation is in notes/shifted-number-reproductive-matching.txt.
* Identification of trace requirements on the same admitted packet: its
  actual generator and Hamiltonian are traceless while its inverse-square
  number readout has trace five. On the full ten-section compact carrier,
  inserting the section Hamiltonian into a total-degree readout gives zero
  trace for every exponent. The ordinary power trace is calculated
  separately; see notes/trace-requirement-identification.txt.
* Direct monomial degree calculations, finite signed traces, rational heat
  profiles, and convergent mode sums.
* The common compact U(2) action, determinant characters, and the native
  polynomial-core commutator of compact energy with the noncompact boost.
* The radial differential calculated from both kernel metrics and the full
  U(2) orbit of geometric directions. On the actual compact degree-projector
  symbols, an explicit change of basis identifies the positive response
  rates with the degree-energy eigenvalues minus one half. The Lean module
  NativeRadialSymbol verifies the compact symbol calculation, its finite
  intertwiner, and the actual packet/return identification; the metric and
  noncompact differential calculations are recorded analytically in
  notes/native-radial-response-calculation.txt.
* Independent formal response-jet and energy-metric algebra, kept as formal
  ODE statements with an explicit Casimir coordinate. These statements do
  not identify an arithmetic parameter with the actual return spectrum.
* Positive-energy necessity for arbitrary complex Casimir: the full
  two-component response Hamiltonian admits a positive-definite Hermitian
  metric exactly when the Casimir is real and strictly below -1. For
  casimir(s)=4s(s-1), this is equivalent to Re(s)=1/2 and Im(s) nonzero.
  CriticalLineEnergyNecessity proves this for arbitrary positive metrics,
  and identifies the matrix action with the faithful formal response band.
* An injective graph map from the four actual compact radial symbols to
  that formal response carrier. DualFaceScaleIdentification proves D J=J A
  for A=compactRate, identifies its normalized response labels (k+2)/2,
  and matches its rates (k+1)/2 with the existing number-value bases.
  Complex-power readouts retain an independent exponent. See
  notes/critical-line-energy-and-dual-scale.txt for the carrier,
  adjointness, and full-history distinctions.
* Exact finite dyadic decomposition of the actual diagonal number readout,
  including its returned alternating weights. DiagonalDirichletBridge
  proves the complex-power scaling for all exponents without an added
  scaling premise, and identifies the diagonal modes covered by the finite
  compact graph. Its critical-line wrapper explicitly requires positive
  response energy; scalar vanishing and reflection symmetry do not supply
  that input. See notes/diagonal-dirichlet-bridge.txt.
* PacketGramEnergy identifies an actual even/odd principal kernel Gram
  matrix and derives its normalized positive weight. Adjointness in that
  fixed matrix forces Im(s)^2=1489/3136 and Re(s)=1/2. CasimirChannelMetric
  calculates the proposed s/(1-s) four-cycle: standard-metric preservation
  is equivalent to Re(s)=1/2, while a varying positive invariant metric
  exists for every s other than 0 and 1. Exact isometric-intertwiner
  requirements and both metric-based scalar-zero wrappers are formalized.
  See notes/packet-gram-and-casimir-channel.txt.
* AntipodalMetricTransfer derives the native marker Gram's half-turn
  invariance and transfers it through a commuting coefficient map. Combined
  with weighted-cycle metric preservation and a nonzero norm, this forces
  standard unitarity; diagonalization is unnecessary. The scalar-zero
  theorem explicitly takes a calculated defect factorization as input.
  If the fixed swap is also the exact square of the same return, faithful
  intertwining instead forces both channel weights to one, hence s=1/2.
  See notes/antipodal-metric-transfer.txt for the coordinate distinction
  and the audit of the proposed arithmetic defect.
* ConjugateAntipodalTransfer replaces linear frame commutation with an
  explicitly stated conjugate-linear relation. It constructs the frame
  diag(1-s,1-s,s,s), which intertwines the native reverse marker cycle
  with the ratio cycle for every s other than 0 and 1, and has the stated
  conjugate symmetry exactly on Re(s)=1/2. Thus this frame condition
  permits nonzero frequencies. Its family reflection and conjugation
  identities hold for every parameter; fixing the parameter is a separate
  condition. The metric transfer and zero-defect wrappers keep this clear.
* CasimirBoundaryResidual calculates the exact finite coefficient sums,
  weighted telescoping identity, and single boundary term of the truncated
  native radial response. The finite defect vanishes at compact polynomial
  termination values. BoostReadoutResidual calculates the nonzero native
  boost/number-readout commutator, including its dyadic vacuum factor.
  Neither calculation identifies its residual with a completed arithmetic
  function. See notes/conjugate-antipodal-and-native-residuals.txt.
* CasimirFrameBalance calculates the native Gram imbalance of the parameter
  frame and its conjugate-antipodal partner. For non-real parameters, equal
  partner Casimir values, equal opposite-channel norms, coincident partner
  frames, and Re(s)=1/2 are equivalent. The real-axis exception is explicit.
* NativeCasimirQuadratic calculates the existing compact radial operator's
  quadratic form as a sum of three nonnegative squared differences. Even
  weak scalar matching on a nonzero vector forces a real nonnegative
  Casimir value. CasimirReadoutResidual applies the native power readout to
  two radial eigenvector seeds with the ordinary and alternating diagonal
  section weights: neither is a Casimir eigenvector for any parameter.
  No quarter-return intertwiner into radial symbols is assumed. These
  finite compact calculations do not identify arithmetic zeros with
  noncompact modes.
  See notes/casimir-frame-balance-and-quadratic-form.txt.

Notes distinguish algebra proved in Lean, analytical calculations, and finite
or numerical diagnostics. No arithmetic zero-to-spectrum theorem is supplied
by a choice of scalar readout. The retained direct readouts remain available
for further work from the reproductive rule.

The calculated finite half-shift is a relation between operator eigenvalues.
It does not assign the exponent s in an arithmetic readout M^(-s) to a
response eigenvalue. Keeping those roles distinct prevents the geometric
half-shift from becoming an assumed arithmetic spectral identification.

Verification
------------
From this directory:

  env -u LEAN_PATH -u LEAN_SRC_PATH python3 scripts/check_hilbert_polya.py --jobs 4
  python3 scripts/verify_hilbert_polya.py

The first command compiles changed dependencies and audits all active check
roots, accepting only propext, Classical.choice, and Quot.sound. The second
checks baseline hashes, the research manifest, and complete local import
coverage. scripts/check_*.py contain the separately scoped diagnostic checks;
they are not substitutes for Lean proofs or infinite-dimensional arguments.

verification/summary.json records the current validation results.
verification/provenance.json records the retained source origins.
verification/research-manifest.json records the active research source hashes.
