# Lean Map: A Sectoral Response Calculus for Exact Closure

Planned canonical module:

- `Drk.Papers.GeneralizedForces`

Current conservative intake declarations:

- `ResponseDirection`
  - source vocabulary for the force-paper directions `q`, `u`, `A`, and
    `Theta`.
- `ExactClosureResponseHierarchy`
  - abstract response hierarchy with first responses `R_a`, Hessian blocks
    `H_ab`, and third responses `T_abc`.
- `BranchMetricCoupling`
  - source object for the revised paper: `G_K(q,u,A,Theta)` is the effective
    branch-resolved metric coupling after radial projection, and
    `barG_K` is its exact-normalized branch-background value.
- `weakFieldNewtonApprox`
  - theorem target stating that the measured weak-field Newton constant is a
    local empirical approximation to `barG_K`, not an upstream primitive.
- `PhaseRadialResponseBlocks`
  - records the blocks needed by the Navier-Stokes route: `H_qq`,
    `H_uTheta`, `H_ATheta`, `T_uATheta`, and `T_AThetaTheta`.
- `GeneralizedForcesIntake`
  - intake object separating source vocabulary and response calculus from any
    downstream fluid regularity claim.
- `SectorPullThroughTarget`
  - first sector-split theorem target for connection and mixed response
    pull-through.
- `ForcesStretchingInput`
  - states that `H_qq` and mixed blocks are candidate inputs for the
    Navier-Stokes stretching route, while the actual stretching theorem still
    remains downstream.
- `ForcesLocalStretchingIdentityTarget`
  - sharpened local theorem target needed by the Navier-Stokes paper: before
    periodic integration or global estimates, the response calculus must
    decompose the stretching density into mixed-block residual, damping-sign
    projected `H_qq` penalty, and divergence flux, without replacing `H_qq`
    by first-response or thermodynamic Hessian data and without using a
    continuation criterion.
- `ForcesLocalPointwiseFormulaShape`
  - source-side formula-shape object naming the four slots before any
    downstream Navier-Stokes projection: stretching density, exact mixed-block
    residual, projected `H_qq` damping penalty, and pre-integration divergence
    flux, including the residual-minus-penalty-plus-flux sign convention.
- `ForcesLocalPointwiseIdentitySourceTheorem`
  - source-paper pointwise theorem target upgrading the formula-shape slots to
    an explicit equality gate: stretching density equals exact mixed-block
    residual minus damping-sign projected `H_qq` penalty plus divergence flux
    before periodic integration, with no first-response, thermodynamic, or
    continuation substitution.
- `forcesLocalPointwiseIdentitySourceTheoremOfTarget`
  - constructor naming that source theorem target from
    `ForcesLocalStretchingIdentityTarget` plus an explicit source equality
    proof gate.
- `ForcesLocalPointwiseFourTermEqualityAudit`
  - source-side audit that the theorem names the same four-term equality later
    required by the Navier-Stokes certificate: stretching-density left side,
    exact mixed-block residual, projected `H_qq` damping penalty, and
    pre-integration divergence flux, without replacing the second
    configuration response by `R_q`, `H_qTheta`, or `H_ThetaTheta`.
- `forcesLocalPointwiseFourTermEqualityAuditOfTheorem`
  - constructor extracting the four-term audit from the source pointwise
    theorem.
- `ForcesLocalPointwiseIdentitySourceProofQueue`
  - ordered source proof queue for that equality: response-block provenance,
    formula slots, mixed residual, projected `H_qq` penalty, divergence flux,
    residual-minus-penalty-plus-flux convention, no periodic cancellation, no
    continuation criterion, then the pointwise equality.
- `forcesLocalPointwiseIdentitySourceProofQueueOfTheorem`
  - constructor extracting the ordered queue from the source theorem target.
- `ForcesSourceManuscriptHqqTargetStatement`,
  `forcesSourceManuscriptHqqTargetStatementOfTarget`,
  `sourceManuscriptHqqTargetNoSubstitutionGate`
  - records that the generalized-forces TeX now states the Navier-Stokes
    local `H_qq` source target, including the stretching, residual, penalty,
    and pre-integration flux slots plus no-substitution guards, while also
    recording that this source statement does not prove the pointwise
    equality.
- `ForcesLocalPointwiseAnalyticObligationSet`,
  `forcesLocalPointwiseAnalyticObligationsOfStatement`,
  `forcesLocalPointwiseAnalyticObligationGate`
  - names the source-side analytic obligations that would actually produce
    the pointwise equality: second configuration differentiability,
    identification of `H_qq` as the second configuration Hessian, exact
    phase-radial and transport-radial mixed expansions, residual purity,
    projected `H_qq` penalty sign from the second response, pre-integration
    divergence form, scalar residual-minus-penalty-plus-flux assembly, the
    residual-minus-penalty-plus-flux equality, and no first-response,
    thermodynamic-Hessian, Gaussian-prototype, or
    Navier-Stokes-continuation substitution.
- `SourceResidualMinusPenaltyFluxScalarIdentity`,
  `source_stretching_le_residual_plus_flux_of_nonnegative_penalty`,
  `source_stretching_plus_penalty_le_residual_plus_flux`
  - source-side scalar algebra for the four-slot identity.  Once the local
    scalar identity has the form `stretching = residual - penalty + flux` and
    the damping-sign `H_qq` penalty is nonnegative, Lean proves the residual
    plus flux upper bound and the retained-penalty form
    `stretching + penalty <= residual + flux`.
- `SourceScalarAssemblyAudit`,
  `sourceScalarAssemblyAuditOfFourTermAudit`,
  `sourceScalarAssemblyAuditGates`,
  `source_scalar_upper_bound_of_assembly_audit`,
  `source_scalar_retained_penalty_bound_of_assembly_audit`
  - slot-matched scalar assembly boundary.  The retained-penalty scalar
    inequality is extracted only after the scalar stretching, residual,
    penalty, and flux quantities are matched to the generalized-forces source
    theorem and its four-term equality audit; the audit also records that the
    scalar penalty slot keeps the source theorem's second-configuration
    `H_qq` provenance rather than becoming a detached nonnegative scalar.  The
    scalar algebra does not prove the analytic response slots themselves.
- `SourceComponentVector3`, `SourceComponentMatrix3`,
  `sourceComponentQuadratic3`,
  `SourceStretchingComponentFactorization`,
  `sourceStretchingComponentFactorizationGates`,
  `source_component_expansion_of_factorization`
  - source-side component factorization target for the Navier-Stokes route.
    After the source scalar assembly audit selects the stretching-density LHS,
    the source theorem may factor it as
    `sum_i sum_j L_i M_ij R_j` using abstract source factors.  These factors
    are not yet downstream vorticity or velocity-gradient representatives,
    and the retained scalar inequality is explicitly not a factorization
    proof.
- `forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations`
  - theorem-producing boundary from the source-side analytic obligation set
    to the generalized-forces pointwise source theorem.  Once the analytic
    obligations are proved, this constructor reads the source equality from
    `residualMinusPenaltyPlusFluxEqualityProved` and preserves the mixed-block,
    `H_qq` penalty, divergence, sign-convention, no-substitution, and
    no-continuation gates.
- `SourceSecondConfigurationHqqAudit`,
  `sourceSecondConfigurationHqqAuditOfAnalyticObligations`,
  `sourceSecondConfigurationHqqAuditGates`
  - separates the derivative provenance for the source `H_qq` slot: second
    configuration differentiability, `H_qq` as the second configuration
    Hessian, second-response penalty provenance, and no first-response,
    thermodynamic-Hessian, or Gaussian-prototype replacement.  This audit is
    required before the source theorem, but is not itself the pointwise
    equality.
- `ForcesLocalPointwiseSourceProductionAudit`,
  `forcesLocalPointwiseSourceProductionAuditOfAnalyticObligations`,
  `hqqDerivativeAuditOfForcesLocalPointwiseSourceProductionAudit`,
  `hqqDerivativeFeedsPenaltyQueueOfForcesLocalPointwiseSourceProductionAudit`,
  `sourceTheoremOfForcesLocalPointwiseSourceProductionAudit`,
  `sourceProductionGatesOfForcesLocalPointwiseAudit`
  - packages the source-side production chain from analytic obligations to the
    generalized-forces source theorem, four-term audit, and ordered source
    proof queue. This gives the downstream Navier-Stokes transfer a single
    source-production boundary and keeps the equality tied to the named
    analytic proof surface rather than to an opaque proposition.  The
    production gate now also requires the source `H_qq` derivative audit and
    the termwise analytic slots before equality assembly: exact mixed
    phase-radial and transport-radial expansions, residual purity,
    second-configuration `H_qq`, projected `H_qq` penalty sign,
    pre-integration divergence flux, and scalar residual-minus-penalty-plus-flux
    assembly.  The new derivative-to-penalty extractor records that the
    source second-configuration derivative audit feeds the ordered `H_qq`
    damping-penalty queue before equality assembly.
