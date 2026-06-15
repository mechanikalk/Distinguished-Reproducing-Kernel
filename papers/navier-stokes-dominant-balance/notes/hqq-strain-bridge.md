# Hqq To Strain Bridge Test

This note isolates the concrete bridge problem suggested by the M16 closure
simulation observation: the `H_qq` closure layer exhibited a core/shell
eigenvalue transition. The Navier-Stokes regularity obstruction is vortex
stretching, which is controlled by the alignment of vorticity with the
positive eigendirections of the strain tensor. The DRK question is whether
these two eigenframe structures are actually the same structure seen before
and after projection.

## Standard PDE Side

Let

```tex
S(u) := \frac12(\nabla u + \nabla u^T)
```

be the strain tensor and let

```tex
\omega := \nabla\times u.
```

For smooth incompressible flow,

```tex
\frac12\frac{d}{dt}\int |\omega|^2 dx
=
\int \omega\cdot S(u)\omega\,dx
-
\nu\int |\nabla\omega|^2 dx.
```

The dangerous term is therefore

```tex
\omega\cdot S(u)\omega.
```

If `lambda_max(S)` is the largest strain eigenvalue, then pointwise

```tex
\omega\cdot S\omega
\le
\lambda_{\max}(S)|\omega|^2.
```

A regularity proof needs a mechanism that prevents the positive stretching
direction from concentrating or aligning too strongly with vorticity.

## DRK Side

Identification from the M16 closure simulations:

- the observed purple/orange core/shell eigen-axis pattern came from the
  second configuration response layer
  `H_qq = d^2 T_cell / dq dq`;
- it was not the simpler `R_q`, `H_qTheta`, or `H_ThetaTheta` response;
- the pattern should be interpreted as closure-density curvature or
  susceptibility, not as a flow field.

The M16 representative used

```tex
W(q)=\exp(-||q-c||^2/\rho^2)
```

and produced

```tex
H_{qq}
=
\frac12\,\mathrm{area}_{cell}\,k_q\,\psi^2\,\mathrm{Hess}(W),
```

where

```tex
\mathrm{Hess}(W)
=
W\left(\frac{4rr^T}{\rho^4}-\frac{2I}{\rho^2}\right).
```

For a unit radial vector `e_r = r/|r|`, the eigenvalues are:

```tex
\lambda_r(Hess W)
=
W\left(\frac{4|r|^2}{\rho^4}-\frac{2}{\rho^2}\right),
```

```tex
\lambda_t(Hess W)
=
-\frac{2W}{\rho^2}
```

on tangential directions. The radial eigenvalue changes sign at

```tex
|r| = \rho/\sqrt{2}.
```

Thus the closure Hessian has a built-in transition radius where the radial
channel becomes expansive while the tangential channels remain contractive.
Before specializing to the Gaussian representative, Lean now records the
general radial crossover as `radialClosureHessianRadialEigenvalue`,
`radialClosureHessianTangentialEigenvalue`,
`RadialClosureHessianEigenSplit`, and `RadialClosureShellThreshold`.
The theorem `radialClosureHessian_shell_condition` proves that

```text
lambda_rad = 0
```

is equivalent to

```text
2 s F''(s) + F'(s) = 0.
```

The Gaussian calculation is then a specialization of this general radial
closure-response equation.  In Lean the Gaussian algebraic anchor is
represented by
`gaussianInclusionRadialEigenvalue_shell_sq`, which proves the zero radial
eigenvalue at squared radius `rho^2 / 2`,
`gaussianInclusionRadialEigenvalue_negative_inside_shell`, which proves
negative radial curvature inside the shell,
`gaussianInclusionRadialEigenvalue_positive_outside_shell`, which proves
positive radial curvature outside the shell, and
`gaussianInclusionTangentialEigenvalue_negative`, which proves tangential
negativity for `W > 0` and `rho != 0`.
These four facts are also collected in `GaussianCoreShellSignSplit` by
`gaussianInclusionCoreShellSignSplit`, so later bridge theorems can depend on
one packaged Gaussian sign-split object.

This remains a smooth Gaussian inclusion representative. It is a real
derivative-supported core/shell pattern, but not yet a theorem about true
material boundary terms.

## Bridge Hypothesis

The desired bridge is not simply `H_qq = S(u)`. That would be too strong and
probably false. The useful statement should be a projected inequality or
eigenframe compatibility theorem.

Candidate forms:

```tex
S(u) = \Pi_{\mathrm{sym}} \mathcal B(H_{qq}) + \text{lower-order/projected terms}
```

or

```tex
\omega\cdot S(u)\omega
\le
C_0 |\omega|^2
-
c_1\,\mathcal C_{qq}(\omega)
+
\mathrm{div}(\cdots),
```

where `B` is the fluid-sector bridge map and `C_qq` is a nonnegative
closure-curvature penalty extracted from the admissible `H_qq` eigenvalue
split.

The best possible version would be:

```tex
\int \omega\cdot S(u)\omega\,dx
\le
C(E_{\mathrm{DRK}},S_{\mathrm{DRK}})
-
c\int \mathcal C_{qq}(\omega)\,dx,
```

with the right side bounded by exact-closure energy/entropy data.

## Minimal Bridge Certificate

The `H_qq` route should be regarded as closed only after five separate pieces
are proved.

1. A projection map from closure Hessians to symmetric velocity-gradient
   representatives:

```tex
\mathcal B:H_{qq}\to S_{\mathrm{rep}}.
```

   The sharpened Lean target for this first piece is
   `HqqProjectedStrainOutputIdentity`.  It names a specific
   second-configuration-response layer and requires the equality

```tex
\mathcal B(\mathcal H_{qq})=S_{\mathrm{rep}}.
```

   The constructor `hqqProjectedStrainOutputIdentityOfM16Layer` attaches this
   equality to the M16 diagnosis, excluding `R_q`, `H_qTheta`,
   `H_ThetaTheta`, flow-field substitution, and auxiliary unprojected output.
   The proof checklist is `HqqProjectedStrainOutputReduction`: it requires
   the same generalized-forces adapter, the same M16 second-response layer,
   the standard projected strain channel, projection/symmetrization
   compatibility, no pressure-projection residue, removal of the antisymmetric
   gradient part, and no first-response, thermodynamic-Hessian, flow-field,
   Gaussian-boundary, or auxiliary unprojected-output substitution.  The
   constructor `hqqProjectedStrainOutputIdentityOfReduction` assembles the
   identity once those gates and the equality are proved.
   Once a closed DRK-to-Navier-Stokes bridge and the standard PDE theorem
   package are available, `hqqBridgeLandsInProjectedStrainRepresentativeOfOutputIdentity`
   promotes the equality to the standard projected-strain landing certificate.

2. Eigenframe compatibility: the positive stretching eigendirections of
   `S(u)` must be constrained by the projected radial/tangential `H_qq`
   eigendata.

3. Strain-alignment audit: the positive strain eigenchannels and vorticity
   alignment channel in `omega · S(u) omega` must be identified in the same
   projected strain frame controlled by `H_qq`.

4. A nonnegative closure-curvature penalty:

```tex
\mathcal C_{qq}(\omega)\ge 0
```

which detects vorticity alignment with the dangerous stretching channel.

5. A residual estimate: the part of `omega · S(u) omega` not absorbed by
   `C_qq` must be controlled by exact DRK energy, entropy, or dominance data.

In the Lean interface this is represented by
`HqqProjectedStretchingInequality`. That package is intentionally still a
proof obligation; it records what would have to be proved before the
continuation-control theorem can use the M16 signal.

The immediate target is now also named as:

```tex
HqqNextAnalyticTarget
hqqNextAnalyticTargetOfM16AndForcesAdapter
```

This keeps the next theorem anchored to the exact observation from the basic
closure simulations: the active layer is the second configuration response
`H_qq = d^2 T_cell / dq dq`, not `R_q`, `H_qTheta`, or
`H_ThetaTheta`.  It also keeps the Gaussian core/shell and directed Gaussian
calculations in their proper role: prototype derivative-supported evidence
which must either be upgraded to `HqqProjectedStretchingInequality` after
projection or be discharged through `HqqRouteFailureHandoffAudit` as a
theorem-level route failure. The constructor ties that target directly to the
generalized-forces closure-response adapter plus the packaged M16 prototype
evidence.

The projected proof is now split into three first subcertificates:

```tex
HqqEigenframeProjectionCertificate
HqqPenaltyPositivityCertificate
HqqExactResidualCertificate
```

These isolate the geometry, sign, and exact-data-residual components of the
argument before the periodic divergence cancellation and finite-interval
integrated estimate are attempted.

The local algebraic identity itself is now named separately:

```tex
HqqForcesLocalTargetSynchronization
hqqForcesLocalTargetSynchronizationOfReduction
HqqLocalStretchingDecomposition
```

This is the pre-integration target for the forces route. The synchronization
audit first ties the local forces reduction to the same next analytic target:
same generalized-forces adapter, same M16 prototype, same response hierarchy,
same second-response diagnosis, same no-substitution exclusions, and no hidden
continuation-critical norm. The decomposition must then identify the classical
stretching density, build the residual from the mixed phase-radial response
family, place the nonnegative `H_qq` penalty with the damping sign, and
identify the remaining flux as a divergence.  It also records two exclusions
forced by the M16 observation: the local decomposition cannot replace `H_qq`
with the first response `R_q`, and it cannot replace it with the thermodynamic
Hessian layers `H_qTheta` or `H_ThetaTheta`.
The projected reduction separately requires this local decomposition to use
the same bridge, pairing, penalty, `H_qq` layer, and generalized-forces mixed
blocks as the other gates.  This prevents the local identity from being proved
in one chart or response package and then silently assembled with another.

The first of these gates has a dedicated reduction:

```tex
HqqEigenframeProjectionReduction
HqqStrainAlignmentAudit
hqqEigenframeProjectionCertificateOfReduction
```

This reduction says that the M16 core/shell eigendata must come through the
generalized-forces adapter, survive projection to the fluid-sector strain
frame, and force the positive strain channels to be subordinate to the
projected `H_qq` eigenframe rather than chosen independently. The alignment
audit adds the PDE-facing check that the vorticity alignment channel is
measured in that same projected strain frame.

The second gate, penalty positivity, is reduced by:

```tex
HqqPenaltyPositivityReduction
hqqPenaltyPositivityCertificateOfReduction
```

This reduction requires the closure-curvature penalty to be built from
projected `H_qq` curvature, the radial/tangential sign split to supply the
coercive channel, dangerous vorticity-strain alignment to be detected, and
nonnegativity to hold pointwise or after periodic integration without borrowing
sign from the residual terms.

The third gate, exact residual control, is reduced by:

```tex
HqqExactResidualReduction
hqqExactResidualCertificateOfReduction
```

This reduction requires the leftover terms after penalty extraction to be
identified as exact closure-response residuals, controlled by generalized
forces, thermodynamic, or hierarchy data, finite on every finite interval, and
free of any hidden continuation-critical bound, source force, or unprojected
gradient residue.

The route also has an explicit theorem-level failure branch:

```tex
HqqRouteFailureCertificate
HqqRouteFailureHandoffAudit
HqqRouteDecision
hqqRouteDecisionOfPeriodicIntegratedEstimate
hqqRouteDecisionOfFirstAnalyticForcesAssembly
hqqRouteDecisionOfFailureHandoff
```

This is intentionally stricter than saying the M16 visualization is
inconclusive. If the route fails, the paper must identify which mathematical
gate fails: eigenframe projection, penalty positivity, local mixed-block
decomposition, exact residual control, or the periodic integrated estimate.
Only after that can the project move to a parallel synchronized positive
mechanism or to the official breakdown alternative. The decision constructors
record the accepted positive exits through the integrated estimate or
forces-sourced first analytic assembly, and the accepted negative exit through
a theorem-level failure handoff. The handoff audit records
that an `H_qq` theorem failure is not by itself a Clay breakdown theorem and
cannot be substituted for
`DRKBreakdownConstructionReduction`.

The first analytic reduction checklist is now named:

```tex
HqqFirstAnalyticReduction
```

It requires:

- generalized-forces provenance through `GeneralizedForcesClosureResponseAdapter`;
- compatibility between that source hierarchy and the route's `H_qq` hierarchy;
- eigenframe projection;
- penalty positivity;
- the pointwise forces-local identity target
  `ForcesLocalPointwiseIdentityProofTarget`;
- the local mixed-block stretching decomposition;
- the ordered pointwise proof queue
  `ForcesLocalPointwiseIdentityProofQueue`;
- exact residual control;
- periodic divergence/flux cancellation;
- finite-interval residual control;
- a non-circularity check saying no continuation-critical bound was inserted
  into the residual estimate.

The checklist is wired to the concrete reductions by:

```tex
HqqFirstAnalyticReductionAssembly
periodicIntegratedHqqStretchingEstimateReductionOfFirstAnalyticAssembly
periodicIntegratedHqqStretchingEstimateOfFirstAnalyticAssembly
hqqStretchingBoundOfFirstAnalyticAssembly
```

This assembly is still a proof obligation.  It says that once the first
checklist accepts the eigenframe, penalty, local-decomposition,
pointwise-identity, ordered pointwise proof-queue, exact-residual,
periodic-flux, and finite-interval residual gates, the projected, flux, and
residual reductions mechanically produce the periodic integrated `H_qq`
stretching estimate and the downstream `HqqStretchingBound` package consumed
by the global estimate.

The pointwise target and queue are explicit Lean gates:

```tex
HqqFirstAnalyticReduction.pointwiseIdentityGate
HqqFirstAnalyticReduction.pointwiseIdentityQueueGate
```

The ordered queue is deliberately local and pre-integration.  It requires the
forces route to discharge, in order, the projected strain pairing, mixed-block
residual identification, flux-divergence identification, damping-sign
penalty identification, and the final pointwise equality before the projected
or periodic integrated estimate can be assembled.  The periodic estimate and
forces-to-stretching/global handoff retain this queue through the
`pointwiseQueueBeforeIntegration` and `pointwiseQueueBeforeGlobalUse` audits.
The queue also exposes `m16PrototypeOnlySeedsEigenframeTarget`, extracted by
`m16PrototypeBoundaryOfForcesQueue`, so the M16 core/shell Hessian calculation
may seed the eigenframe target but not the bridge, penalty-sign,
residual-control, or pointwise-equality proof.  Those audits are not
substitutes for the stretching theorem; they only ensure that the eventual
theorem is proved in the DRK-forces order rather than by using periodic
cancellation, prototype Gaussian signs, or a hidden continuation norm as a
local proof.

The projected target identity/inequality is:

```tex
\omega\cdot S(u)\omega
=
\mathcal R_{\mathrm{DRK}}(\omega,H_{qq})
-
\mathcal C_{qq}(\omega)
+
\operatorname{div}J,
```

with the divergence integrating to zero on the periodic torus and
`\mathcal R_DRK` controlled by exact normalized closure data.

## Periodic Integrated Target

The immediate Clay-facing version is now isolated as
`PeriodicIntegratedHqqStretchingEstimate`. It requires:

- a projected `HqqProjectedStretchingInequality`;
- `PeriodicDivergenceFluxCancellation`: the flux term produced by the
  projected decomposition is a genuine periodic divergence and its boundary
  contribution vanishes on `T^3`;
- `ExactDRKResidualFiniteIntervalControl`: the residual is bounded on every
  finite time interval using exact DRK data, without assuming the
  continuation-critical vorticity or high-Sobolev bound;
- an integrated stretching-production bound.

The periodic flux gate is reduced by:

```tex
PeriodicDivergenceFluxCancellationReduction
periodicDivergenceFluxCancellationOfReduction
```

This reduction requires the projected flux to be identified, to be a genuine
divergence in the standard torus chart, to have no boundary contribution by
periodicity, and to contain no hidden source or unprojected gradient residue.

The finite-interval residual gate is reduced by:

```tex
ExactDRKResidualFiniteIntervalReduction
exactDRKResidualFiniteIntervalControlOfReduction
```

This reduction requires exact residual provenance to become a finite-time
bound using only exact DRK data, thermodynamic and hierarchy inputs, all-data
compatibility, and no assumed continuation-critical norm.

The reduction gates are now assembled by:

```tex
HqqProjectedStretchingInequalityReduction
hqqProjectedStretchingInequalityOfReduction
localDecompositionOfHqqProjectedInequality
PeriodicIntegratedHqqStretchingEstimateReduction
periodicIntegratedHqqStretchingEstimateOfReduction
HqqFirstAnalyticReductionAssembly
periodicIntegratedHqqStretchingEstimateOfFirstAnalyticAssembly
hqqStretchingBoundOfFirstAnalyticAssembly
```

The first constructor turns the eigenframe, penalty, and exact-residual
reductions, together with the local mixed-block decomposition, into the
projected `H_qq` stretching inequality. The local-decomposition extractor
keeps that pre-integration identity available to the periodic flux and
residual gates.  Its synchronization checks require the same bridge, pairing,
penalty, `H_qq` layer, and generalized-forces mixed blocks across the local
identity and the projected certificate. The periodic constructor then combines
that projected reduction with periodic flux cancellation and finite-interval
residual control to produce the periodic integrated estimate. The first
analytic assembly records the same implication while also checking that the
first proof checklist accepts each gate.

The map `hqqProjectedInequalityOfPeriodicIntegratedEstimate` records that this
periodic theorem supplies the abstract projected inequality package used by
the downstream route. The map
`hqqStretchingBoundOfPeriodicIntegratedEstimate` records the next step: the
periodic integrated theorem supplies the `HqqStretchingBound` input consumed
by the global estimate route. The first-analytic assembly now has the direct
composition map `hqqStretchingBoundOfFirstAnalyticAssembly`.

## Why Hqq Is A Better First Candidate Than Phase-Radial Blocks

The phase-radial blocks are still important, but `H_qq` has three advantages:

1. It is directly second spatial response, matching the spatial curvature
   nature of strain.
2. It already exhibited core/shell eigensplitting in M16.
3. Its Gaussian representative gives an explicit sign-change radius and
   eigenframe, which can be tested against concentration scenarios.

The phase-radial family may enter later as the correction that couples the
closure-curvature barrier to phase/vorticity transport.

## Concrete Next Lemmas

The next paper should try to prove or refute these lemmas in the DRK
fluid-sector setting.

### Lemma A: Hqq Eigenframe Projection

There exists a fluid-sector bridge map `B` from closure Hessians to symmetric
velocity-gradient representatives such that the principal strain directions
are constrained by the projected `H_qq` eigenframe.

### Lemma B: Hqq Stretching Bound

For admissible exact closure trajectories,

```tex
\omega\cdot S(u)\omega
```

is bounded above by an exact closure-curvature expression involving `H_qq`
plus divergence or dissipative terms.

### Lemma C: Core/Shell Barrier

The `H_qq` core/shell transition prevents persistent alignment of vorticity
with an unbounded positive strain eigenvalue inside the first-correction
dominant-balance regime.

### Lemma D: Directed Inclusion Test

For the directed representative

```tex
W(q)=\exp(-||q-c||^2/\rho^2+\beta\langle u,q-c\rangle/\rho),
```

writing the exponent as `E`, the Hessian has the form

```tex
\mathrm{Hess}(W)=W(\nabla E\nabla E^T-2I/\rho^2).
```

Thus the biased `gradE gradE^T` eigenaxis should be compared to the strain
eigenaxis. If the bias tracks the stretching direction, the directed M16 model
is a useful local testbed for the DRK regularity mechanism.  The interpretation
remains closure-density curvature/susceptibility rather than a flow-field
calculation.

The Lean interface now records the scalar sign test as
`DirectedGaussianAnisotropicSignSplit`: the longitudinal eigenvalue

```tex
W(|\nabla E|^2 - 2/\rho^2)
```

is negative below `|\nabla E|^2 = 2/\rho^2`, zero at the threshold, and
positive above it, while the transverse eigenvalue remains negative.

The local residual-minus-penalty algebra is also now a small proved Lean
brick.  `ResidualMinusPenaltyFluxScalarIdentity` records the scalar shadow of

```tex
stretching = residual - penalty + flux,
```

with `penalty >= 0`.  The theorem
`stretching_le_residual_plus_flux_of_nonnegative_penalty` discards the
nonnegative damping term to get the upper bound by residual plus flux, while
`stretching_plus_penalty_le_residual_plus_flux` retains the penalty on the
left:

```tex
stretching + penalty \le residual + flux.
```

The periodic corollary
`stretching_plus_penalty_le_bound_of_flux_vanishes_and_residual_le` records the
next algebraic step: if the flux term cancels and the residual is bounded by
`bound`, then

```tex
stretching + penalty \le bound.
```

This does not prove the local identity, the flux cancellation theorem, or the
residual estimate.  It fixes the absorption algebra that those analytic
certificates must feed.

Lean also now packages the bookkeeping step as
`HqqRetainedPenaltyAbsorptionAudit`.  The constructor
`hqqRetainedPenaltyAbsorptionAuditOfPeriodicIntegratedEstimate` takes a
completed `PeriodicIntegratedHqqStretchingEstimate` and records that the scalar
absorption lemma is available only after divergence cancellation, the exact
finite-interval residual bound, the local-to-integrated order audit, and the
projected gate-separation audit have all been supplied.  This is still not the
continuation-critical bound; it is the formal handoff from the local
residual-minus-penalty identity to the retained-penalty absorption shape that
the global estimate must consume.

The radial and directed prototype calculations are packaged together as
`M16HqqPrototypeEvidence`. This package keeps the key caveat attached: the
patterns are derivative-supported Gaussian representative evidence, not yet a
computed material interface or boundary theorem.

## Failure Modes

The `H_qq` route fails if:

- the bridge from closure Hessian to strain is only an analogy and not a
  theorem;
- the `H_qq` eigenvalue split can coexist with arbitrary vorticity alignment;
- the local mixed-block identity cannot be proved with the same bridge,
  pairing, penalty, `H_qq` layer, and generalized-forces mixed blocks;
- the core/shell transition is a feature of Gaussian representatives only and
  does not survive exact closure;
- the resulting bound controls only subcritical norms.

These failure modes are useful: they define the experiments and theorem
checks needed before claiming progress toward Clay-level regularity.
