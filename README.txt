HILBERT-POLYA RESEARCH COPY
==========================

This checkout keeps the final paper's Lean sources intact and places research
extensions in HilbertPolya/, with their checks in hp_checks/ and calculations
in notes/. The manuscript and the parent Lean tree are not changed here.
The companion paper outline is notes/paper-outline.txt; it maps the main
results to their Lean declarations and includes the explicit readout inverses.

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
* Shifted number energy on those same histories. For every complex s, its
  power readout W_s is an algebraic automorphism of the polynomial core,
  with explicit inverse W_(-s). Its four-slot history lift is also an
  automorphism; it preserves and reflects matching, and supplies the unique
  matched preimage. An actual compact packet has an exactly zero scalar
  trace and an invertible readout operator. The completed diagonal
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
  compact graph. Its generic critical-line wrapper takes positive response
  energy; CompletedReadoutBridge now supplies that certificate for the native
  endpoint and exact binomial formulas. See notes/diagonal-dirichlet-bridge.txt
  and notes/completed-readout-bridge.txt.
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
* SkewScaleQuadratic proves the negative Casimir quadratic for an arbitrary
  finite positive metric and a skew-adjoint scale matrix. Nonstationary
  weak matching forces a real Casimir below -1 and therefore the existing
  critical-line/frame-balance conclusions. Its metric, skew-adjointness,
  and matching hypotheses remain explicit.
* BergmanMomentProduct combines the formal recurrence and boundary flux
  into an exact finite moment/product identity, including zero Casimir.
  These polynomial moments use the compact radial interval. Their product
  has the compact termination roots and is positive for negative real
  Casimir; no noncompact vacuum pairing is inferred from its name.
* NoncompactProjectorQuadratic verifies a discrete Hardy factorization for
  the noncompact projector coefficient recurrence recorded in the native
  metric calculation. It places the finite-support quadratic strictly
  below minus the rank norm. NoncompactRadialIdentification now verifies
  its formal differential/symbol identification; an arithmetic zero is not
  assumed to supply a mode.
  See notes/skew-scale-and-radial-moment-product.txt for the scalar-volume
  counterpart, the actual boost comparison, and verification scope.

* NoncompactBoundaryZeros constructs the unique normalized response at every
  complex Casimir, proves its weak residual is zero, and places every finite
  endpoint zero on the nonreal critical line. Positive response energy and
  native frame balance follow. At those endpoint zeros the rank-weighted
  linear moment is nonzero; zero flux alone is weaker than a zero endpoint.
* NoncompactRadialIdentification proves the exact cubic conjugation of the
  native noncompact radial differential expression and its intertwining
  with the weighted projector recurrence on formal power series. The symbol
  map is injective and identifies the canonical response as a nonzero formal
  radial eigenmode. The accompanying note derives the finite Jacobi
  characteristic polynomials and a native Cayley/binomial coefficient change
  from ResponseJet; 834 rational diagnostics check the polynomial identities
  and root counts through degree 12. These endpoint functions are not yet
  identified with an arithmetic readout or an infinite spectral boundary.
  See notes/noncompact-boundary-polynomials.txt.

* DualFaceBinomialBridge proves the exact all-degree binomial transform from
  signed, projector-weighted radial coefficients to the noncompact response.
  Its finite moment/product expansion therefore inherits the critical-line,
  positive-energy and native frame-balance consequences at every endpoint
  zero. DualFaceBinomialInversion proves the exact inverse by finite forward
  differences. The transform requires no convergence or additional spectral
  premise. See notes/dual-face-binomial-bridge.txt for the corrected factors
  and a native threshold calculation relevant to any later infinite limit.

* DualFaceGeneratingBridge identifies the Taylor coefficients of the actual
  cubic normalized symbol with an invertible binomial transform of the
  compact radial coefficients. Compact termination and a nonzero top forward
  difference certify the exact Newton degree. The inverse recovers the finite
  moment/product expressions with their Casimir factor, including at zero.
* NoncompactChristoffelDarboux proves the discrete Green identity and the
  resulting finite endpoint orthogonality. The differentiated recurrence
  gives the confluent identity by finite telescoping; positive rank norm
  proves every finite boundary root is simple and gives its endpoint
  derivative sign relation. The Casimir chain rule preserves simplicity
  after substituting mu=4s(s-1), because the only possible zero derivative
  factor, s=1/2, is already excluded by the endpoint root-location theorem.
  See notes/dual-face-generating-and-christoffel-darboux.txt for the formal
  generating identities, compact examples, and the distinction between this
  sign relation and a full root-order interlacing theorem.

* NoncompactSpectralResidues eliminates the boundary factor between the
  linear moment and confluent identities. At every finite endpoint root,
  the moment/slope ratio is real and strictly positive. The ordinary
  s-derivative is purely imaginary and nonzero after the Casimir substitution.
* NoncompactMomentBounds proves the sharp weighted Cauchy-Schwarz bound for
  every complex sequence, with equality for constant sequences.
* NoncompactMomentResolvent proves that the positive ratio is the actual
  punctured-limit pole coefficient of M_N/v_(N+1), including its Casimir
  coordinate factor. An explicit forced sequence solves the recurrence
  with a zero exterior endpoint and recovers the quotient through its
  weighted pairing. The finite matrix inverse and spectral-measure
  interpretation are calculated in notes/noncompact-spectral-residues.txt.
  The 834 exact rational diagnostics include the retained-boundary energy
  identity, zero-parameter value, and first two infinity coefficients.

* NoncompactResolventHerglotz proves the exact residue upper bound, its
  equality at the first endpoint root, and the forced Green pairing against
  every finite boundary eigenmode. The corrected conjugate identity proves
  that mu*R_N(mu) preserves half-planes. The quotient itself has the opposite
  sign, calculated directly from the positive energy of its forced solution.
  Complex differentiability off the real axis is proved separately. See
  notes/noncompact-resolvent-herglotz.txt for the sign conventions, the sharp
  first case, and the distinction between finite identities and a limiting
  arithmetic identification.

* CompletedReadoutBridge proves reflection/conjugation symmetry for the
  native endpoint, moment and quotient. At a native endpoint zero, its unified
  theorem derives positive energy, a real-eigenvalue formal response jet,
  endpoint simplicity and four-marker Gram balance without a separate hpos
  argument. The extended certificate supplies all pole/threshold exclusions,
  four-channel unitarity and fourth-power identity directly from the same zero. The binomial formula inherits the same certificate by equality.
  Unused generic-readout wrappers with external adjointness, cycle-metric,
  balanced-defect or weak-matching inputs have been removed. See
  notes/completed-readout-bridge.txt for the complete premise flow.

* NoncompactRegularResolvent removes the zero-Casimir division by summing
  polynomial step quotients. Its forced recurrence and moment pairing hold
  at every parameter away from genuine endpoint poles, including zero. The
  zero value is an explicit finite harmonic sum, and complex differentiability
  at zero is proved. Existing forced-response APIs remain available.
* NoncompactEndpointCharacterization identifies endpoint vanishing exactly
  with a nonzero solution of the finite recurrence and zero boundary condition.
  Initial-value uniqueness also proves homogeneous Dirichlet uniqueness away
  from the endpoint spectrum. See notes/noncompact-regular-resolvent.txt for
  these identities, finite-index scope and the corrected step coefficient.

* DeformedProjectorHardy retains the native rank metric while allowing real
  stiffness profiles a_0>1 and a_(d+1)-a_d>=1. Exact finite Hardy and Green
  identities place every deformed endpoint root in real Casimir mu<-1,
  giving critical-line location and positive response energy. The native
  profile and Newton coefficients are recovered exactly. These inequalities
  define a sufficient deformation class; they do not select an arithmetic
  profile from the datum.
* DeformedNewtonCoefficients calculates the corrected first Newton
  coefficients and the first root-sharing constraint. Arbitrary profiles
  do not retain the native nested product. The general continuant formula
  is derived analytically in notes/deformed-projector-hardy.txt.
* NoncompactRiccatiResolvent derives finite response-ratio, pivot and
  reciprocal-pivot recurrences, together with recovery of stiffness from
  the response's moment/flux ratio. One fixed profile requires that ratio
  to be independent of the spectral parameter. CompletedReadoutBridge now
  supplies the unitary four-cycle and formal eigenjet certificate at the
  deformed endpoint zeros. The new diagnostic script has 909 exact checks
  across six profiles through endpoint degree 8.
* DeformedBinomialBridge formalizes the affine-stiffness binomial operator
  conjugacy and all-degree product formula, identifies the product with
  the actual deformed Newton coefficients, and transfers the finite
  endpoint critical-line theorem. DeformedNewtonFlux gives the exact
  triangular Newton moment system, retaining the correct coefficient
  (k+1)*choose(N+2,k+2). The full flux equations characterize the response.
  See notes/deformed-binomial-bridge.txt for the formal results, corrected
  factorial normalization, general mode calculations and a direct test of
  raw odd/beta partial sums as proposed response endpoints.
* DeformedLeadingStiffness gives a bijection between positive profiles and
  normalized positive leading-coefficient sequences, with exact Hardy ratio
  conditions. DeformedResponsePolynomial identifies those scalars with the
  genuine all-degree polynomial coefficients of the existing responses and
  Newton functions, including degree, evaluation and normalization laws.
  These leading data do not replace the full lower-coefficient flux equations.
* DirectArithmeticStiffness formally rules out the direct odd/beta prefix
  identification: equal Casimir values at z=2 and z=-1 produce unequal
  prefixes and reconstructed stiffnesses. CompletedCasimirDescent proves
  that reflection symmetry gives a unique function of the Casimir, preserving
  conjugation and normalization. It assumes no analyticity or positivity.
  See notes/deformed-leading-stiffness.txt for the precise matching boundary
  and exact counterexamples to degree-only or Taylor-truncation identification.
* PositiveStiffnessEnergy removes the growth premise for strict finite edge
  energy, negative real Casimir roots and critical-line location of nonreal
  pullback roots. Positivity is needed only on the finite edges being used.
  SquareIncrementStiffness supplies unrestricted real coordinates for the
  base-at-least-two Hardy subclass and, with an exponential base, the entire
  strict Hardy class. Both coverage statements are exact equivalences.
  UnconditionalStiffnessHardy collects the full nonreal spectral certificate,
  positive-leading-sequence wrappers and exact real-root/threshold examples.
  See notes/positive-stiffness-energy.txt for the two distinct conclusions
  and the difference between finite edge energy and response-band energy.

* EndpointTransportSuppliers calculates G_s=diag(Im(s)^2,1), Hamiltonian
  adjointness, scale skew-adjointness, nonstationarity, weak Casimir matching
  and unitary four-channel transport from the same native endpoint zero.
  Its coefficient vector embeds as the already defined kernelScaleJet.
  Positive-stiffness nonreal endpoints inherit the same construction. The
  fixed packet Gram is separately proved incompatible with the first native
  endpoint, clarifying why its old adjointness wrapper was retired. See
  notes/endpoint-transport-premises.txt for the remaining generic hypotheses.

* DirichletCriticalLineTransfer proves Gram balance on both faces at all
  strip zeros of the Gaussian product from Dirichlet GRH. OneEdgeArithmeticFit
  determines the unique first stiffness at each height. The companion file
  extensions/ArithmeticRootClosure.lean applies the released RH and Dirichlet
  GRH statements as explicit hypotheses in the earlier paper's root model.
  JointOrbitBoundedness and ScatteringJointFixedPoint in the same directory
  characterize simultaneous return by two forward-orbit bounds and connect
  it to the poles of the explicit modular scattering coefficient.
  See notes/arithmetic-closure-from-dirichlet-grh.txt for the Weil form and
  the obstruction for the fixed radial Casimir.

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
  python3 extensions/check_arithmetic_root_closure.py

The first command compiles changed dependencies and audits all active check
roots, accepting only propext, Classical.choice, and Quot.sound. The second
checks baseline hashes, the research manifest, and complete local import
coverage. The third rebuilds the archived spectral-compatibility sources
and checks the arithmetic and scattering extensions in this workspace.
scripts/check_*.py contain the separately scoped diagnostic checks;
they are not substitutes for Lean proofs or infinite-dimensional arguments.

verification/summary.json records the current validation results.
verification/provenance.json records the retained source origins.
verification/research-manifest.json records the active research source hashes.
