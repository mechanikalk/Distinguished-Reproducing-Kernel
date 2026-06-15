import Drk.Papers.NoFreeParameters

/-!
# A Sectoral Response Calculus for Exact Closure

Conservative Lean intake for the sectoral response calculus paper.  This module records
the response-direction vocabulary and first theorem targets needed downstream
by the Navier-Stokes dominant-balance paper.  It does not assert that these
interfaces already prove a fluid-sector regularity estimate.
-/

namespace Drk
namespace GeneralizedForces

universe u

open scoped BigOperators

/-- The response directions used by the sectoral response calculus and by the Navier-Stokes
`H_qq` route. -/
inductive ResponseDirection where
  | q
  | u
  | A
  | Theta
deriving DecidableEq, Repr

/-- Abstract response hierarchy of exact closure:
first responses `R_a`, Hessian blocks `H_ab`, and third responses `T_abc`. -/
structure ExactClosureResponseHierarchy where
  Response : ResponseDirection → Type u
  First : (a : ResponseDirection) → Response a → Prop
  Hessian : (a b : ResponseDirection) → Response a → Response b → Prop
  Third :
    (a b c : ResponseDirection) →
      Response a → Response b → Response c → Prop

/-- The specific response blocks that the Navier-Stokes stretching route wants
to test: `H_qq` plus phase-radial and transport-radial mixed blocks. -/
structure PhaseRadialResponseBlocks (H : ExactClosureResponseHierarchy.{u}) where
  hqqAvailable : Prop
  hUThetaAvailable : Prop
  hAThetaAvailable : Prop
  tUAThetaAvailable : Prop
  tAThetaThetaAvailable : Prop

/-- Intake record for the sectoral response calculus paper.  The status fields separate
source-paper vocabulary from theorem-level Navier-Stokes consequences. -/
structure GeneralizedForcesIntake where
  hierarchy : ExactClosureResponseHierarchy.{u}
  phaseRadialBlocks : PhaseRadialResponseBlocks hierarchy
  sectorVocabularyAvailable : Prop
  responseCalculusAvailable : Prop
  noFluidRegularityTheoremClaimed : Prop

def generalizedForcesIntakeGates
    (intake : GeneralizedForcesIntake.{u}) : Prop :=
  intake.phaseRadialBlocks.hqqAvailable ∧
    intake.phaseRadialBlocks.hUThetaAvailable ∧
    intake.phaseRadialBlocks.hAThetaAvailable ∧
    intake.phaseRadialBlocks.tUAThetaAvailable ∧
    intake.phaseRadialBlocks.tAThetaThetaAvailable ∧
    intake.sectorVocabularyAvailable ∧
    intake.responseCalculusAvailable ∧
    intake.noFluidRegularityTheoremClaimed

/-- First sector-split target from the claim ledger: decompose the connection
direction into carrier, local-frame, and shared-scalar sectors. -/
structure SectorPullThroughTarget (H : ExactClosureResponseHierarchy.{u}) where
  connectionDirectionSplits : Prop
  firstResponsePullsThrough : Prop
  hAThetaPullsThrough : Prop
  tUAThetaPullsThrough : Prop

/-- Local target for the Navier-Stokes route: the sectoral response hierarchy
must supply the response blocks used in the stretching certificate, while the
actual stretching estimate remains a downstream theorem. -/
structure ForcesStretchingInput (H : ExactClosureResponseHierarchy.{u}) where
  blocks : PhaseRadialResponseBlocks H
  hqqCandidateForStrainProjection : Prop
  mixedBlocksCandidateForResidualControl : Prop
  downstreamStretchingTheoremStillRequired : Prop

/-- The local identity target needed by the Navier-Stokes stretching route.
This is still an intake/theorem-target object, not a regularity theorem: it
  says what the sectoral response calculus would have to prove before
periodic cancellation or global continuation estimates can be used. -/
structure ForcesLocalStretchingIdentityTarget
    (H : ExactClosureResponseHierarchy.{u}) where
  blocks : PhaseRadialResponseBlocks H
  hqqIsSecondConfigurationHessian : Prop
  mixedBlocksBuildResidual : Prop
  localStretchingDensityDecompositionTarget : Prop
  projectedHqqPenaltyHasDampingSign : Prop
  fluxTargetIdentifiedBeforeIntegration : Prop
  excludesFirstResponseReplacement : Prop
  excludesThermodynamicHessianReplacement : Prop
  noContinuationCriterionUsedLocally : Prop

/-- Formula-shape certificate for the local forces identity.  This is still a
source-paper theorem target, not a Navier-Stokes estimate: it separates the
four pointwise slots that the downstream paper must later identify with the
classical vorticity-stretching density, exact mixed-block residual,
damping-sign `H_qq` penalty, and divergence flux. -/
structure ForcesLocalPointwiseFormulaShape
    {H : ExactClosureResponseHierarchy.{u}}
    (target : ForcesLocalStretchingIdentityTarget H) where
  usesSamePhaseRadialBlocks : Prop
  stretchingDensitySlotNamed : Prop
  mixedResidualSlotNamed : Prop
  hqqPenaltySlotNamed : Prop
  minusHqqPenaltySignConventionNamed : Prop
  divergenceFluxSlotNamedBeforeIntegration : Prop
  pointwiseBeforeIntegrationNotIntegratedIdentity : Prop
  excludesFirstResponseOrThermodynamicReplacement : Prop
  noContinuationCriterionInFormulaShape : Prop

/-- Source-paper theorem target for the local pointwise identity needed
downstream by Navier-Stokes.  The formula-shape object names the slots; this
  object is the place where the sectoral response calculus paper must actually prove
that the local stretching density is residual minus the damping-sign `H_qq`
penalty plus a divergence flux, all before periodic integration. -/
structure ForcesLocalPointwiseIdentitySourceTheorem
    {H : ExactClosureResponseHierarchy.{u}}
    (target : ForcesLocalStretchingIdentityTarget H) where
  formulaShape : ForcesLocalPointwiseFormulaShape target
  pointwiseEqualityProvedAtSource : Prop
  equalityUsesSamePhaseRadialBlocks : Prop
  mixedResidualIsBuiltFromExactBlocks : Prop
  projectedHqqPenaltyHasDampingSignAtSource : Prop
  divergenceFluxBeforeIntegrationAtSource : Prop
  residualMinusPenaltyPlusFluxSignConvention : Prop
  noFirstResponseOrThermodynamicReplacementAtSource : Prop
  noPeriodicCancellationUsedInPointwiseProof : Prop
  noContinuationCriterionUsedInPointwiseProof : Prop

/-- Source-side four-term audit for the local pointwise identity.  This is the
generalized-forces counterpart of the downstream Navier-Stokes term audit: the
source theorem must identify a stretching-density left-hand side and exactly
three right-hand slots, namely exact mixed residual, damping-sign `H_qq`
penalty, and pre-integration divergence flux. -/
structure ForcesLocalPointwiseFourTermEqualityAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target) where
  formulaShape : ForcesLocalPointwiseFormulaShape target
  sameFormulaShapeAsSourceTheorem : Prop
  lhsIsStretchingDensitySlot : Prop
  rhsResidualIsExactMixedBlockSlot : Prop
  rhsPenaltyIsProjectedHqqDampingSlot : Prop
  rhsFluxIsPreIntegrationDivergenceSlot : Prop
  equalityHasResidualMinusPenaltyPlusFluxShape : Prop
  noFirstResponseOrThermodynamicReplacement : Prop
  noPeriodicCancellationOrContinuationCriterion : Prop

/-- Ordered source proof queue for the generalized-forces local pointwise
identity.  This is still upstream of Navier-Stokes: first prove the response
block provenance and formula slots, then identify the exact mixed residual,
then the projected `H_qq` damping-sign penalty, then the divergence flux, and
only then assemble the pointwise equality. -/
structure ForcesLocalPointwiseIdentitySourceProofQueue
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target) where
  responseBlocksBeforeFormulaSlots : Prop
  formulaSlotsBeforeEquality : Prop
  mixedResidualBeforeEquality : Prop
  hqqPenaltyBeforeEquality : Prop
  divergenceFluxBeforeEquality : Prop
  residualMinusPenaltyPlusFluxBeforeEquality : Prop
  noPeriodicCancellationBeforePointwiseEquality : Prop
  noContinuationCriterionBeforePointwiseEquality : Prop
  sourceEqualityAfterAllLocalGates : Prop

/-- Scalar algebra for the generalized-forces local identity.  This is the
source-side numerical shadow of the pointwise statement: stretching equals the
exact mixed residual minus the damping-sign `H_qq` penalty plus a
pre-integration flux. -/
structure SourceResidualMinusPenaltyFluxScalarIdentity where
  stretching : ℝ
  residual : ℝ
  penalty : ℝ
  flux : ℝ
  residualMinusPenaltyPlusFlux : stretching = residual - penalty + flux
  penalty_nonneg : 0 ≤ penalty

/-- Source-side scalar sign extraction: a nonnegative damping-sign `H_qq`
penalty in the residual-minus-penalty-plus-flux identity gives an upper bound
by the residual plus flux. -/
theorem source_stretching_le_residual_plus_flux_of_nonnegative_penalty
    (identity : SourceResidualMinusPenaltyFluxScalarIdentity) :
    identity.stretching ≤ identity.residual + identity.flux := by
  rw [identity.residualMinusPenaltyPlusFlux]
  linarith [identity.penalty_nonneg]

/-- Source-side retained-penalty algebra: the same scalar identity can be read
as `stretching + penalty <= residual + flux`.  This is the exact algebraic
shape later used by the Navier-Stokes retained-penalty absorption audit. -/
theorem source_stretching_plus_penalty_le_residual_plus_flux
    (identity : SourceResidualMinusPenaltyFluxScalarIdentity) :
    identity.stretching + identity.penalty ≤
      identity.residual + identity.flux := by
  rw [identity.residualMinusPenaltyPlusFlux]
  ring_nf
  exact le_rfl

/-- Source-side scalar assembly audit tied to a particular generalized-forces
pointwise theorem.  The scalar identity is useful only after it is matched to
the four theorem slots: stretching density, exact mixed residual, projected
`H_qq` damping penalty, and pre-integration flux. -/
structure SourceScalarAssemblyAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target) where
  scalarIdentity : SourceResidualMinusPenaltyFluxScalarIdentity
  sourceTheoremHasPointwiseEquality : Prop
  scalarStretchingMatchesSourceLhs : Prop
  scalarResidualMatchesMixedBlockSlot : Prop
  scalarPenaltyMatchesProjectedHqqSlot : Prop
  scalarPenaltyUsesSecondConfigurationHqq : Prop
  scalarFluxMatchesDivergenceSlot : Prop
  signConventionMatchesSourceTheorem : Prop
  fourTermAuditMatchedBeforeScalarUse : Prop
  scalarAlgebraAvailableAfterSlotMatch : Prop
  scalarAlgebraDoesNotProveAnalyticSlots : Prop

/-- Build the source scalar assembly audit from a source theorem, its
four-term equality audit, and a concrete scalar identity.  The slot-matching
fields remain explicit proof obligations: the constructor packages them
without treating scalar algebra as the analytic source theorem. -/
def sourceScalarAssemblyAuditOfFourTermAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target)
    (fourTermAudit : ForcesLocalPointwiseFourTermEqualityAudit sourceTheorem)
    (identity : SourceResidualMinusPenaltyFluxScalarIdentity)
    (scalarAlgebraDoesNotProveAnalyticSlots : Prop) :
    SourceScalarAssemblyAudit sourceTheorem where
  scalarIdentity := identity
  sourceTheoremHasPointwiseEquality :=
    sourceTheorem.pointwiseEqualityProvedAtSource
  scalarStretchingMatchesSourceLhs :=
    fourTermAudit.lhsIsStretchingDensitySlot
  scalarResidualMatchesMixedBlockSlot :=
    fourTermAudit.rhsResidualIsExactMixedBlockSlot
  scalarPenaltyMatchesProjectedHqqSlot :=
    fourTermAudit.rhsPenaltyIsProjectedHqqDampingSlot
  scalarPenaltyUsesSecondConfigurationHqq :=
    sourceTheorem.projectedHqqPenaltyHasDampingSignAtSource ∧
      fourTermAudit.rhsPenaltyIsProjectedHqqDampingSlot
  scalarFluxMatchesDivergenceSlot :=
    fourTermAudit.rhsFluxIsPreIntegrationDivergenceSlot
  signConventionMatchesSourceTheorem :=
    sourceTheorem.residualMinusPenaltyPlusFluxSignConvention ∧
      fourTermAudit.equalityHasResidualMinusPenaltyPlusFluxShape
  fourTermAuditMatchedBeforeScalarUse :=
    fourTermAudit.sameFormulaShapeAsSourceTheorem ∧
      fourTermAudit.lhsIsStretchingDensitySlot ∧
      fourTermAudit.rhsResidualIsExactMixedBlockSlot ∧
      fourTermAudit.rhsPenaltyIsProjectedHqqDampingSlot ∧
      fourTermAudit.rhsFluxIsPreIntegrationDivergenceSlot
  scalarAlgebraAvailableAfterSlotMatch :=
    identity.stretching + identity.penalty ≤ identity.residual + identity.flux
  scalarAlgebraDoesNotProveAnalyticSlots :=
    scalarAlgebraDoesNotProveAnalyticSlots

/-- Combined source-side gate before the scalar retained-penalty inequality
may be read as the scalar shadow of the generalized-forces pointwise theorem. -/
def sourceScalarAssemblyAuditGates
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target}
    (audit : SourceScalarAssemblyAudit sourceTheorem) : Prop :=
  audit.sourceTheoremHasPointwiseEquality ∧
    audit.scalarStretchingMatchesSourceLhs ∧
    audit.scalarResidualMatchesMixedBlockSlot ∧
    audit.scalarPenaltyMatchesProjectedHqqSlot ∧
    audit.scalarPenaltyUsesSecondConfigurationHqq ∧
    audit.scalarFluxMatchesDivergenceSlot ∧
    audit.signConventionMatchesSourceTheorem ∧
    audit.fourTermAuditMatchedBeforeScalarUse ∧
    audit.scalarAlgebraAvailableAfterSlotMatch ∧
    audit.scalarAlgebraDoesNotProveAnalyticSlots

/-- Extract the source-side scalar upper bound from a slot-matched scalar
assembly audit. -/
theorem source_scalar_upper_bound_of_assembly_audit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target}
    (audit : SourceScalarAssemblyAudit sourceTheorem) :
    audit.scalarIdentity.stretching ≤
      audit.scalarIdentity.residual + audit.scalarIdentity.flux :=
  source_stretching_le_residual_plus_flux_of_nonnegative_penalty audit.scalarIdentity

/-- Extract the retained-penalty source-side scalar inequality from a
slot-matched scalar assembly audit. -/
theorem source_scalar_retained_penalty_bound_of_assembly_audit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target}
    (audit : SourceScalarAssemblyAudit sourceTheorem) :
    audit.scalarIdentity.stretching + audit.scalarIdentity.penalty ≤
      audit.scalarIdentity.residual + audit.scalarIdentity.flux :=
  source_stretching_plus_penalty_le_residual_plus_flux audit.scalarIdentity

/-- Abstract three-component source vector used by the source-side
factorization theorem.  The generalized-forces layer does not import the
Navier-Stokes fluid chart; downstream modules identify these factors with
projected curl representatives only after source transfer. -/
abbrev SourceComponentVector3 := Fin 3 → ℝ

/-- Abstract three-by-three source matrix used by the source-side
factorization theorem. -/
abbrev SourceComponentMatrix3 := Fin 3 → Fin 3 → ℝ

/-- Source-side component contraction `sum_i sum_j L_i M_ij R_j`. -/
noncomputable def sourceComponentQuadratic3
    (left : SourceComponentVector3)
    (middle : SourceComponentMatrix3)
    (right : SourceComponentVector3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, left i * middle i j * right j

/-- Source-side component factorization of the stretching-density LHS.  This
is still upstream of Navier-Stokes: the factors are abstract source factors,
not yet projected vorticity or velocity-gradient representatives. -/
structure SourceStretchingComponentFactorization
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target}
    (audit : SourceScalarAssemblyAudit sourceTheorem) where
  leftFactor : SourceComponentVector3
  middleFactor : SourceComponentMatrix3
  rightFactor : SourceComponentVector3
  sourceComponentExpansion :
    audit.scalarIdentity.stretching =
      sourceComponentQuadratic3 leftFactor middleFactor rightFactor
  sourceAssemblyGatesBeforeFactorization : Prop
  sourceLhsIsStretchingDensitySlot : Prop
  sourceComponentFrameSelected : Prop
  leftFactorIsSourceCurlSlot : Prop
  middleFactorIsSourceGradientSlot : Prop
  rightFactorIsSameSourceCurlSlot : Prop
  leftAndRightFactorsUseSameSourceRepresentative : Prop
  indexContractionProvedAtSource : Prop
  noResidualPenaltyFluxUsedAsFactor : Prop
  noScalarInequalitySubstitutesForFactorization : Prop
  noProjectionAverageThermodynamicOrContinuationProxy : Prop

/-- Gates for the source-side component factorization. -/
def sourceStretchingComponentFactorizationGates
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target}
    {audit : SourceScalarAssemblyAudit sourceTheorem}
    (factorization : SourceStretchingComponentFactorization audit) : Prop :=
  sourceScalarAssemblyAuditGates audit ∧
    factorization.sourceAssemblyGatesBeforeFactorization ∧
    factorization.sourceLhsIsStretchingDensitySlot ∧
    factorization.sourceComponentFrameSelected ∧
    factorization.leftFactorIsSourceCurlSlot ∧
    factorization.middleFactorIsSourceGradientSlot ∧
    factorization.rightFactorIsSameSourceCurlSlot ∧
    factorization.leftAndRightFactorsUseSameSourceRepresentative ∧
    factorization.indexContractionProvedAtSource ∧
    factorization.noResidualPenaltyFluxUsedAsFactor ∧
    factorization.noScalarInequalitySubstitutesForFactorization ∧
    factorization.noProjectionAverageThermodynamicOrContinuationProxy

/-- Extract the source-side component expansion from a completed
factorization object. -/
theorem source_component_expansion_of_factorization
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target}
    {audit : SourceScalarAssemblyAudit sourceTheorem}
    (factorization : SourceStretchingComponentFactorization audit) :
    audit.scalarIdentity.stretching =
      sourceComponentQuadratic3
        factorization.leftFactor
        factorization.middleFactor
        factorization.rightFactor :=
  factorization.sourceComponentExpansion

/-- Source-manuscript statement for the Navier-Stokes local `H_qq` target.
This records that the generalized-forces TeX now states the four-slot target
inside the source paper itself, while explicitly not proving the pointwise
equality. -/
structure ForcesSourceManuscriptHqqTargetStatement
    {H : ExactClosureResponseHierarchy.{u}}
    (target : ForcesLocalStretchingIdentityTarget H) where
  formulaShape : ForcesLocalPointwiseFormulaShape target
  sourceManuscriptStatesTarget : Prop
  sourceManuscriptNamesStretchingSlot : Prop
  sourceManuscriptNamesMixedResidualSlot : Prop
  sourceManuscriptNamesHqqPenaltySlot : Prop
  sourceManuscriptNamesPreIntegrationFluxSlot : Prop
  sourceManuscriptUsesResidualMinusPenaltyPlusFluxConvention : Prop
  sourceManuscriptExcludesFirstResponseReplacement : Prop
  sourceManuscriptExcludesThermodynamicHessianReplacement : Prop
  sourceManuscriptExcludesFlowFieldReplacement : Prop
  sourceManuscriptExcludesGaussianPrototypeReplacement : Prop
  sourceManuscriptDoesNotProvePointwiseEquality : Prop

/-- The local identity target itself supplies the formula-shape slots that the
Navier-Stokes paper must later prove in the projected fluid chart. -/
def forcesLocalPointwiseFormulaShapeOfTarget
    {H : ExactClosureResponseHierarchy.{u}}
    (target : ForcesLocalStretchingIdentityTarget H) :
    ForcesLocalPointwiseFormulaShape target where
  usesSamePhaseRadialBlocks :=
    target.blocks.hqqAvailable ∧
      target.blocks.hUThetaAvailable ∧
      target.blocks.hAThetaAvailable ∧
      target.blocks.tUAThetaAvailable ∧
      target.blocks.tAThetaThetaAvailable
  stretchingDensitySlotNamed :=
    target.localStretchingDensityDecompositionTarget
  mixedResidualSlotNamed :=
    target.mixedBlocksBuildResidual
  hqqPenaltySlotNamed :=
    target.hqqIsSecondConfigurationHessian ∧
      target.projectedHqqPenaltyHasDampingSign
  minusHqqPenaltySignConventionNamed :=
    target.localStretchingDensityDecompositionTarget ∧
      target.projectedHqqPenaltyHasDampingSign
  divergenceFluxSlotNamedBeforeIntegration :=
    target.fluxTargetIdentifiedBeforeIntegration
  pointwiseBeforeIntegrationNotIntegratedIdentity :=
    target.localStretchingDensityDecompositionTarget ∧
      target.fluxTargetIdentifiedBeforeIntegration ∧
      target.noContinuationCriterionUsedLocally
  excludesFirstResponseOrThermodynamicReplacement :=
    target.excludesFirstResponseReplacement ∧
      target.excludesThermodynamicHessianReplacement
  noContinuationCriterionInFormulaShape :=
    target.noContinuationCriterionUsedLocally

/-- Package the source-manuscript statement from the local identity target.
The final field is supplied separately because the source section states the
target but does not close the source equality theorem. -/
def forcesSourceManuscriptHqqTargetStatementOfTarget
    {H : ExactClosureResponseHierarchy.{u}}
    (target : ForcesLocalStretchingIdentityTarget H)
    (sourceManuscriptStatesTarget : Prop)
    (sourceManuscriptExcludesFlowFieldReplacement : Prop)
    (sourceManuscriptExcludesGaussianPrototypeReplacement : Prop)
    (sourceManuscriptDoesNotProvePointwiseEquality : Prop) :
    ForcesSourceManuscriptHqqTargetStatement target where
  formulaShape := forcesLocalPointwiseFormulaShapeOfTarget target
  sourceManuscriptStatesTarget := sourceManuscriptStatesTarget
  sourceManuscriptNamesStretchingSlot :=
    (forcesLocalPointwiseFormulaShapeOfTarget target).stretchingDensitySlotNamed
  sourceManuscriptNamesMixedResidualSlot :=
    (forcesLocalPointwiseFormulaShapeOfTarget target).mixedResidualSlotNamed
  sourceManuscriptNamesHqqPenaltySlot :=
    (forcesLocalPointwiseFormulaShapeOfTarget target).hqqPenaltySlotNamed
  sourceManuscriptNamesPreIntegrationFluxSlot :=
    (forcesLocalPointwiseFormulaShapeOfTarget target).divergenceFluxSlotNamedBeforeIntegration
  sourceManuscriptUsesResidualMinusPenaltyPlusFluxConvention :=
    (forcesLocalPointwiseFormulaShapeOfTarget target).minusHqqPenaltySignConventionNamed
  sourceManuscriptExcludesFirstResponseReplacement :=
    target.excludesFirstResponseReplacement
  sourceManuscriptExcludesThermodynamicHessianReplacement :=
    target.excludesThermodynamicHessianReplacement
  sourceManuscriptExcludesFlowFieldReplacement :=
    sourceManuscriptExcludesFlowFieldReplacement
  sourceManuscriptExcludesGaussianPrototypeReplacement :=
    sourceManuscriptExcludesGaussianPrototypeReplacement
  sourceManuscriptDoesNotProvePointwiseEquality :=
    sourceManuscriptDoesNotProvePointwiseEquality

/-- Combined no-substitution and no-proof gate from the source-manuscript
target statement. -/
def sourceManuscriptHqqTargetNoSubstitutionGate
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (statement : ForcesSourceManuscriptHqqTargetStatement target) : Prop :=
  statement.sourceManuscriptStatesTarget ∧
    statement.sourceManuscriptNamesStretchingSlot ∧
    statement.sourceManuscriptNamesMixedResidualSlot ∧
    statement.sourceManuscriptNamesHqqPenaltySlot ∧
    statement.sourceManuscriptNamesPreIntegrationFluxSlot ∧
    statement.sourceManuscriptUsesResidualMinusPenaltyPlusFluxConvention ∧
    statement.sourceManuscriptExcludesFirstResponseReplacement ∧
    statement.sourceManuscriptExcludesThermodynamicHessianReplacement ∧
    statement.sourceManuscriptExcludesFlowFieldReplacement ∧
    statement.sourceManuscriptExcludesGaussianPrototypeReplacement ∧
    statement.sourceManuscriptDoesNotProvePointwiseEquality

/-- Analytic obligation set behind the generalized-forces local pointwise
identity.  This is the next proof layer after the source manuscript states the
target: it names the differentiability, response-block expansion, penalty-sign,
and divergence-form facts that would actually produce the source equality. -/
structure ForcesLocalPointwiseAnalyticObligationSet
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (statement : ForcesSourceManuscriptHqqTargetStatement target) where
  sourceStatement : ForcesSourceManuscriptHqqTargetStatement target
  sameStatementAsSource : sourceStatement = statement
  secondConfigurationDerivativeExists : Prop
  hqqEqualsSecondConfigurationHessian : Prop
  mixedPhaseRadialExpansionExact : Prop
  mixedTransportRadialExpansionExact : Prop
  residualUsesOnlyExactMixedBlocks : Prop
  projectedHqqPenaltySignProvedFromSecondResponse : Prop
  fluxWrittenAsDivergenceBeforeIntegration : Prop
  scalarResidualMinusPenaltyFluxAssemblyAvailable : Prop
  residualMinusPenaltyPlusFluxEqualityProved : Prop
  noFirstResponseSubstitutionInProof : Prop
  noThermodynamicHessianSubstitutionInProof : Prop
  noGaussianPrototypeSubstitutionInProof : Prop
  noNavierStokesContinuationCriterionInProof : Prop

/-- Constructor for the analytic obligation set.  The final equality field is
still an input: this object records exactly what must be proved, but does not
derive the local pointwise identity by itself. -/
def forcesLocalPointwiseAnalyticObligationsOfStatement
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (statement : ForcesSourceManuscriptHqqTargetStatement target)
    (secondConfigurationDerivativeExists : Prop)
    (hqqEqualsSecondConfigurationHessian : Prop)
    (mixedPhaseRadialExpansionExact : Prop)
    (mixedTransportRadialExpansionExact : Prop)
    (residualUsesOnlyExactMixedBlocks : Prop)
    (projectedHqqPenaltySignProvedFromSecondResponse : Prop)
    (fluxWrittenAsDivergenceBeforeIntegration : Prop)
    (scalarResidualMinusPenaltyFluxAssemblyAvailable : Prop)
    (residualMinusPenaltyPlusFluxEqualityProved : Prop)
    (noNavierStokesContinuationCriterionInProof : Prop) :
    ForcesLocalPointwiseAnalyticObligationSet statement where
  sourceStatement := statement
  sameStatementAsSource := rfl
  secondConfigurationDerivativeExists := secondConfigurationDerivativeExists
  hqqEqualsSecondConfigurationHessian := hqqEqualsSecondConfigurationHessian
  mixedPhaseRadialExpansionExact := mixedPhaseRadialExpansionExact
  mixedTransportRadialExpansionExact := mixedTransportRadialExpansionExact
  residualUsesOnlyExactMixedBlocks := residualUsesOnlyExactMixedBlocks
  projectedHqqPenaltySignProvedFromSecondResponse :=
    projectedHqqPenaltySignProvedFromSecondResponse
  fluxWrittenAsDivergenceBeforeIntegration :=
    fluxWrittenAsDivergenceBeforeIntegration
  scalarResidualMinusPenaltyFluxAssemblyAvailable :=
    scalarResidualMinusPenaltyFluxAssemblyAvailable
  residualMinusPenaltyPlusFluxEqualityProved :=
    residualMinusPenaltyPlusFluxEqualityProved
  noFirstResponseSubstitutionInProof :=
    statement.sourceManuscriptExcludesFirstResponseReplacement
  noThermodynamicHessianSubstitutionInProof :=
    statement.sourceManuscriptExcludesThermodynamicHessianReplacement
  noGaussianPrototypeSubstitutionInProof :=
    statement.sourceManuscriptExcludesGaussianPrototypeReplacement
  noNavierStokesContinuationCriterionInProof :=
    noNavierStokesContinuationCriterionInProof

/-- Combined gate for the source-side analytic obligations that must be closed
before the source theorem can be imported downstream. -/
def forcesLocalPointwiseAnalyticObligationGate
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) : Prop :=
  sourceManuscriptHqqTargetNoSubstitutionGate obligations.sourceStatement ∧
    obligations.secondConfigurationDerivativeExists ∧
    obligations.hqqEqualsSecondConfigurationHessian ∧
    obligations.mixedPhaseRadialExpansionExact ∧
    obligations.mixedTransportRadialExpansionExact ∧
    obligations.residualUsesOnlyExactMixedBlocks ∧
    obligations.projectedHqqPenaltySignProvedFromSecondResponse ∧
    obligations.fluxWrittenAsDivergenceBeforeIntegration ∧
    obligations.scalarResidualMinusPenaltyFluxAssemblyAvailable ∧
    obligations.residualMinusPenaltyPlusFluxEqualityProved ∧
    obligations.noFirstResponseSubstitutionInProof ∧
    obligations.noThermodynamicHessianSubstitutionInProof ∧
    obligations.noGaussianPrototypeSubstitutionInProof ∧
    obligations.noNavierStokesContinuationCriterionInProof

/-- Proof-carrying closure packet for the generalized-forces analytic
obligation set.  Unlike `ForcesLocalPointwiseAnalyticObligationSet`, whose
fields name the source obligations as propositions, this packet can only be
constructed after each named obligation is supplied as proof data. -/
structure ForcesLocalPointwiseAnalyticClosurePacket
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) where
  sourceStatementGateClosed :
    sourceManuscriptHqqTargetNoSubstitutionGate obligations.sourceStatement
  secondConfigurationDerivativeClosed :
    obligations.secondConfigurationDerivativeExists
  hqqEqualsSecondConfigurationHessianClosed :
    obligations.hqqEqualsSecondConfigurationHessian
  mixedPhaseRadialExpansionClosed :
    obligations.mixedPhaseRadialExpansionExact
  mixedTransportRadialExpansionClosed :
    obligations.mixedTransportRadialExpansionExact
  residualUsesOnlyExactMixedBlocksClosed :
    obligations.residualUsesOnlyExactMixedBlocks
  projectedHqqPenaltySignClosed :
    obligations.projectedHqqPenaltySignProvedFromSecondResponse
  fluxDivergenceBeforeIntegrationClosed :
    obligations.fluxWrittenAsDivergenceBeforeIntegration
  scalarResidualPenaltyFluxAssemblyClosed :
    obligations.scalarResidualMinusPenaltyFluxAssemblyAvailable
  residualMinusPenaltyFluxEqualityClosed :
    obligations.residualMinusPenaltyPlusFluxEqualityProved
  noFirstResponseSubstitutionClosed :
    obligations.noFirstResponseSubstitutionInProof
  noThermodynamicHessianSubstitutionClosed :
    obligations.noThermodynamicHessianSubstitutionInProof
  noGaussianPrototypeSubstitutionClosed :
    obligations.noGaussianPrototypeSubstitutionInProof
  noContinuationCriterionClosed :
    obligations.noNavierStokesContinuationCriterionInProof
  rowsUseOneStatementChartBranch : Prop
  rowsUseOneStatementChartBranchClosed : rowsUseOneStatementChartBranch
  boundaryScopeNamedForSourceProof : Prop
  boundaryScopeNamedForSourceProofClosed : boundaryScopeNamedForSourceProof
  sourceProofHashesFrozen : Prop
  sourceProofHashesFrozenClosed : sourceProofHashesFrozen

/-- The analytic obligation gate follows from a proof-carrying closure packet. -/
def forcesLocalPointwiseAnalyticObligationGateOfClosurePacket
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (packet : ForcesLocalPointwiseAnalyticClosurePacket obligations) :
    forcesLocalPointwiseAnalyticObligationGate obligations := by
  dsimp [forcesLocalPointwiseAnalyticObligationGate]
  exact
    ⟨packet.sourceStatementGateClosed,
      packet.secondConfigurationDerivativeClosed,
      packet.hqqEqualsSecondConfigurationHessianClosed,
      packet.mixedPhaseRadialExpansionClosed,
      packet.mixedTransportRadialExpansionClosed,
      packet.residualUsesOnlyExactMixedBlocksClosed,
      packet.projectedHqqPenaltySignClosed,
      packet.fluxDivergenceBeforeIntegrationClosed,
      packet.scalarResidualPenaltyFluxAssemblyClosed,
      packet.residualMinusPenaltyFluxEqualityClosed,
      packet.noFirstResponseSubstitutionClosed,
      packet.noThermodynamicHessianSubstitutionClosed,
      packet.noGaussianPrototypeSubstitutionClosed,
      packet.noContinuationCriterionClosed⟩

/-- Side gates that must remain attached to an accepted analytic closure packet
before it is handed to a source chart. -/
def forcesLocalPointwiseAnalyticClosurePacketGates
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (packet : ForcesLocalPointwiseAnalyticClosurePacket obligations) : Prop :=
  forcesLocalPointwiseAnalyticObligationGate obligations ∧
    packet.rowsUseOneStatementChartBranch ∧
    packet.boundaryScopeNamedForSourceProof ∧
    packet.sourceProofHashesFrozen

/-- A proof-carrying analytic closure packet closes its own side gates. -/
def forcesLocalPointwiseAnalyticClosurePacketGatesClosed
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (packet : ForcesLocalPointwiseAnalyticClosurePacket obligations) :
    forcesLocalPointwiseAnalyticClosurePacketGates packet := by
  dsimp [forcesLocalPointwiseAnalyticClosurePacketGates]
  exact
    ⟨forcesLocalPointwiseAnalyticObligationGateOfClosurePacket packet,
      packet.rowsUseOneStatementChartBranchClosed,
      packet.boundaryScopeNamedForSourceProofClosed,
      packet.sourceProofHashesFrozenClosed⟩

/-- Proof-carrying first subpacket for the source `H_qq` analytic closure:
second-configuration differentiability and the identification
`H_qq = D_q D_q T_K` in one selected chart.  It deliberately does not prove the
projected penalty sign, mixed residual expansion, divergence flux, or four-term
pointwise equality. -/
structure SecondConfigurationHqqDerivativeClosurePacket
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) where
  sourceStatementGateClosed :
    sourceManuscriptHqqTargetNoSubstitutionGate obligations.sourceStatement
  secondConfigurationDerivativeClosed :
    obligations.secondConfigurationDerivativeExists
  hqqEqualsSecondConfigurationHessianClosed :
    obligations.hqqEqualsSecondConfigurationHessian
  hqqPenaltySlotIsSecondResponseSlotClosed :
    obligations.sourceStatement.sourceManuscriptNamesHqqPenaltySlot ∧
      obligations.sourceStatement.formulaShape.hqqPenaltySlotNamed
  noFirstResponseSubstitutionClosed :
    obligations.noFirstResponseSubstitutionInProof
  noThermodynamicHessianSubstitutionClosed :
    obligations.noThermodynamicHessianSubstitutionInProof
  noGaussianPrototypeSubstitutionClosed :
    obligations.noGaussianPrototypeSubstitutionInProof
  derivativeRowsUseSelectedChartBranch : Prop
  derivativeRowsUseSelectedChartBranchClosed :
    derivativeRowsUseSelectedChartBranch
  derivativeSourceHashesFrozen : Prop
  derivativeSourceHashesFrozenClosed :
    derivativeSourceHashesFrozen

/-- Chart-level witness beneath the derivative closure packet.  It records the
single response chart, branch, domain, and twice-configuration derivative
calculation that are needed before the source proof may claim
`H_qq = D_q D_q T_K`. -/
structure SelectedSecondConfigurationHqqChartWitness
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) where
  sourceStatementGateClosed :
    sourceManuscriptHqqTargetNoSubstitutionGate obligations.sourceStatement
  responseChartSelected : Prop
  responseChartSelectedClosed : responseChartSelected
  derivativeDomainNamed : Prop
  derivativeDomainNamedClosed : derivativeDomainNamed
  closureMapAndBranchFixed : Prop
  closureMapAndBranchFixedClosed : closureMapAndBranchFixed
  configurationPathAdmissible : Prop
  configurationPathAdmissibleClosed : configurationPathAdmissible
  twiceConfigurationDifferentiable :
    obligations.secondConfigurationDerivativeExists
  secondDerivativeIdentifiedWithHqq :
    obligations.hqqEqualsSecondConfigurationHessian
  hqqPenaltySlotIsSecondResponseSlot :
    obligations.sourceStatement.sourceManuscriptNamesHqqPenaltySlot ∧
      obligations.sourceStatement.formulaShape.hqqPenaltySlotNamed
  noFirstResponseSubstitutionClosed :
    obligations.noFirstResponseSubstitutionInProof
  noThermodynamicHessianSubstitutionClosed :
    obligations.noThermodynamicHessianSubstitutionInProof
  noGaussianPrototypeSubstitutionClosed :
    obligations.noGaussianPrototypeSubstitutionInProof
  metricOrFormPairingNamed : Prop
  metricOrFormPairingNamedClosed : metricOrFormPairingNamed
  derivativeSourceHashesFrozen : Prop
  derivativeSourceHashesFrozenClosed : derivativeSourceHashesFrozen

/-- Gates for the selected response chart witness. -/
def selectedSecondConfigurationHqqChartWitnessGates
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (witness : SelectedSecondConfigurationHqqChartWitness obligations) : Prop :=
  witness.responseChartSelected ∧
    witness.derivativeDomainNamed ∧
    witness.closureMapAndBranchFixed ∧
    witness.configurationPathAdmissible ∧
    obligations.secondConfigurationDerivativeExists ∧
    obligations.hqqEqualsSecondConfigurationHessian ∧
    witness.metricOrFormPairingNamed ∧
    witness.derivativeSourceHashesFrozen

/-- A selected response chart witness closes its own chart gates. -/
def selectedSecondConfigurationHqqChartWitnessGatesClosed
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (witness : SelectedSecondConfigurationHqqChartWitness obligations) :
    selectedSecondConfigurationHqqChartWitnessGates witness := by
  dsimp [selectedSecondConfigurationHqqChartWitnessGates]
  exact
    ⟨witness.responseChartSelectedClosed,
      witness.derivativeDomainNamedClosed,
      witness.closureMapAndBranchFixedClosed,
      witness.configurationPathAdmissibleClosed,
      witness.twiceConfigurationDifferentiable,
      witness.secondDerivativeIdentifiedWithHqq,
      witness.metricOrFormPairingNamedClosed,
      witness.derivativeSourceHashesFrozenClosed⟩

/-- Promote a selected response chart witness to the proof-carrying derivative
closure packet. -/
def secondConfigurationHqqDerivativeClosurePacketOfChartWitness
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (witness : SelectedSecondConfigurationHqqChartWitness obligations) :
    SecondConfigurationHqqDerivativeClosurePacket obligations where
  sourceStatementGateClosed := witness.sourceStatementGateClosed
  secondConfigurationDerivativeClosed :=
    witness.twiceConfigurationDifferentiable
  hqqEqualsSecondConfigurationHessianClosed :=
    witness.secondDerivativeIdentifiedWithHqq
  hqqPenaltySlotIsSecondResponseSlotClosed :=
    witness.hqqPenaltySlotIsSecondResponseSlot
  noFirstResponseSubstitutionClosed :=
    witness.noFirstResponseSubstitutionClosed
  noThermodynamicHessianSubstitutionClosed :=
    witness.noThermodynamicHessianSubstitutionClosed
  noGaussianPrototypeSubstitutionClosed :=
    witness.noGaussianPrototypeSubstitutionClosed
  derivativeRowsUseSelectedChartBranch :=
    witness.responseChartSelected ∧
      witness.derivativeDomainNamed ∧
      witness.closureMapAndBranchFixed ∧
      witness.configurationPathAdmissible ∧
      witness.metricOrFormPairingNamed
  derivativeRowsUseSelectedChartBranchClosed :=
    ⟨witness.responseChartSelectedClosed,
      witness.derivativeDomainNamedClosed,
      witness.closureMapAndBranchFixedClosed,
      witness.configurationPathAdmissibleClosed,
      witness.metricOrFormPairingNamedClosed⟩
  derivativeSourceHashesFrozen := witness.derivativeSourceHashesFrozen
  derivativeSourceHashesFrozenClosed :=
    witness.derivativeSourceHashesFrozenClosed

/-- Gate for the proof-carrying second-configuration derivative subpacket. -/
def secondConfigurationHqqDerivativeClosurePacketGates
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (packet : SecondConfigurationHqqDerivativeClosurePacket obligations) :
    Prop :=
  obligations.secondConfigurationDerivativeExists ∧
    obligations.hqqEqualsSecondConfigurationHessian ∧
    (obligations.sourceStatement.sourceManuscriptNamesHqqPenaltySlot ∧
      obligations.sourceStatement.formulaShape.hqqPenaltySlotNamed) ∧
    obligations.noFirstResponseSubstitutionInProof ∧
    obligations.noThermodynamicHessianSubstitutionInProof ∧
    obligations.noGaussianPrototypeSubstitutionInProof ∧
    packet.derivativeRowsUseSelectedChartBranch ∧
    packet.derivativeSourceHashesFrozen

/-- A proof-carrying derivative subpacket closes its own gate. -/
def secondConfigurationHqqDerivativeClosurePacketGatesClosed
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (packet : SecondConfigurationHqqDerivativeClosurePacket obligations) :
    secondConfigurationHqqDerivativeClosurePacketGates packet := by
  dsimp [secondConfigurationHqqDerivativeClosurePacketGates]
  exact
    ⟨packet.secondConfigurationDerivativeClosed,
      packet.hqqEqualsSecondConfigurationHessianClosed,
      packet.hqqPenaltySlotIsSecondResponseSlotClosed,
      packet.noFirstResponseSubstitutionClosed,
      packet.noThermodynamicHessianSubstitutionClosed,
      packet.noGaussianPrototypeSubstitutionClosed,
      packet.derivativeRowsUseSelectedChartBranchClosed,
      packet.derivativeSourceHashesFrozenClosed⟩

/-- Source-side audit for the derivative identity behind the Navier-Stokes
`H_qq` slot.  This isolates the part of the generalized-forces proof that
must establish genuine second configuration differentiability and the
identification `H_qq = D_q D_q T_K` before the four-slot pointwise equality is
assembled. -/
structure SourceSecondConfigurationHqqAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) where
  sourceStatement : ForcesSourceManuscriptHqqTargetStatement target
  secondConfigurationDerivativeExists : Prop
  hqqEqualsSecondConfigurationHessian : Prop
  hqqPenaltySlotIsSecondResponseSlot : Prop
  projectedPenaltySignUsesSecondResponse : Prop
  derivativeAuditBeforeFourTermEquality : Prop
  noFirstResponseSubstitution : Prop
  noThermodynamicHessianSubstitution : Prop
  noGaussianPrototypeSubstitution : Prop
  noDerivativeAuditAsPointwiseEqualitySubstitute : Prop

/-- Build the source `H_qq` derivative audit from the generalized-forces
analytic obligations.  This still does not prove the four-term equality by
itself; it only separates the derivative provenance needed before that
equality can be produced. -/
def sourceSecondConfigurationHqqAuditOfAnalyticObligations
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) :
    SourceSecondConfigurationHqqAudit obligations where
  sourceStatement := obligations.sourceStatement
  secondConfigurationDerivativeExists :=
    obligations.secondConfigurationDerivativeExists
  hqqEqualsSecondConfigurationHessian :=
    obligations.hqqEqualsSecondConfigurationHessian
  hqqPenaltySlotIsSecondResponseSlot :=
    obligations.sourceStatement.sourceManuscriptNamesHqqPenaltySlot ∧
      obligations.sourceStatement.formulaShape.hqqPenaltySlotNamed
  projectedPenaltySignUsesSecondResponse :=
    obligations.projectedHqqPenaltySignProvedFromSecondResponse
  derivativeAuditBeforeFourTermEquality :=
    obligations.secondConfigurationDerivativeExists ∧
      obligations.hqqEqualsSecondConfigurationHessian ∧
      obligations.projectedHqqPenaltySignProvedFromSecondResponse
  noFirstResponseSubstitution :=
    obligations.noFirstResponseSubstitutionInProof
  noThermodynamicHessianSubstitution :=
    obligations.noThermodynamicHessianSubstitutionInProof
  noGaussianPrototypeSubstitution :=
    obligations.noGaussianPrototypeSubstitutionInProof
  noDerivativeAuditAsPointwiseEqualitySubstitute :=
    obligations.sourceStatement.sourceManuscriptDoesNotProvePointwiseEquality

/-- Combined gate for the source-side second-configuration `H_qq` audit. -/
def sourceSecondConfigurationHqqAuditGates
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (audit : SourceSecondConfigurationHqqAudit obligations) : Prop :=
  audit.secondConfigurationDerivativeExists ∧
    audit.hqqEqualsSecondConfigurationHessian ∧
    audit.hqqPenaltySlotIsSecondResponseSlot ∧
    audit.projectedPenaltySignUsesSecondResponse ∧
    audit.derivativeAuditBeforeFourTermEquality ∧
    audit.noFirstResponseSubstitution ∧
    audit.noThermodynamicHessianSubstitution ∧
    audit.noGaussianPrototypeSubstitution

/-- The derivative subpacket plus the separate projected-penalty sign proof
closes the gate for the canonical analytic-obligation-derived
`SourceSecondConfigurationHqqAudit`.  The penalty sign is kept separate because
it is a later analytic row, not part of the derivative identity itself. -/
def sourceSecondConfigurationHqqAuditGatesOfDerivativeClosurePacket
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (packet : SecondConfigurationHqqDerivativeClosurePacket obligations)
    (projectedPenaltySignClosed :
      obligations.projectedHqqPenaltySignProvedFromSecondResponse) :
    sourceSecondConfigurationHqqAuditGates
      (sourceSecondConfigurationHqqAuditOfAnalyticObligations obligations) := by
  dsimp
    [sourceSecondConfigurationHqqAuditGates,
      sourceSecondConfigurationHqqAuditOfAnalyticObligations]
  exact
    ⟨packet.secondConfigurationDerivativeClosed,
      packet.hqqEqualsSecondConfigurationHessianClosed,
      packet.hqqPenaltySlotIsSecondResponseSlotClosed,
      projectedPenaltySignClosed,
      ⟨packet.secondConfigurationDerivativeClosed,
        packet.hqqEqualsSecondConfigurationHessianClosed,
        projectedPenaltySignClosed⟩,
      packet.noFirstResponseSubstitutionClosed,
      packet.noThermodynamicHessianSubstitutionClosed,
      packet.noGaussianPrototypeSubstitutionClosed⟩

/-- Build the source-theorem target from a local identity target and an
explicit source equality gate.  This constructor does not prove the equality;
  it records the exact theorem the sectoral response calculus paper must supply. -/
def forcesLocalPointwiseIdentitySourceTheoremOfTarget
    {H : ExactClosureResponseHierarchy.{u}}
    (target : ForcesLocalStretchingIdentityTarget H)
    (pointwiseEqualityProvedAtSource : Prop) :
    ForcesLocalPointwiseIdentitySourceTheorem target where
  formulaShape := forcesLocalPointwiseFormulaShapeOfTarget target
  pointwiseEqualityProvedAtSource := pointwiseEqualityProvedAtSource
  equalityUsesSamePhaseRadialBlocks :=
    (forcesLocalPointwiseFormulaShapeOfTarget target).usesSamePhaseRadialBlocks
  mixedResidualIsBuiltFromExactBlocks :=
    target.mixedBlocksBuildResidual
  projectedHqqPenaltyHasDampingSignAtSource :=
    target.hqqIsSecondConfigurationHessian ∧
      target.projectedHqqPenaltyHasDampingSign
  divergenceFluxBeforeIntegrationAtSource :=
    target.fluxTargetIdentifiedBeforeIntegration
  residualMinusPenaltyPlusFluxSignConvention :=
    target.localStretchingDensityDecompositionTarget ∧
      target.projectedHqqPenaltyHasDampingSign ∧
      (forcesLocalPointwiseFormulaShapeOfTarget target).minusHqqPenaltySignConventionNamed
  noFirstResponseOrThermodynamicReplacementAtSource :=
    target.excludesFirstResponseReplacement ∧
      target.excludesThermodynamicHessianReplacement
  noPeriodicCancellationUsedInPointwiseProof :=
    (forcesLocalPointwiseFormulaShapeOfTarget target).pointwiseBeforeIntegrationNotIntegratedIdentity ∧
      target.fluxTargetIdentifiedBeforeIntegration
  noContinuationCriterionUsedInPointwiseProof :=
    target.noContinuationCriterionUsedLocally

/-- Once the source-side analytic obligations are actually proved, they supply
the generalized-forces pointwise source theorem targeted by the Navier-Stokes
route.  This is the first theorem-producing boundary after the obligation set:
the equality gate is read from
`residualMinusPenaltyPlusFluxEqualityProved`, while the no-substitution and
no-continuation fields are preserved from the obligation package. -/
def forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) :
    ForcesLocalPointwiseIdentitySourceTheorem target where
  formulaShape := obligations.sourceStatement.formulaShape
  pointwiseEqualityProvedAtSource :=
    obligations.residualMinusPenaltyPlusFluxEqualityProved
  equalityUsesSamePhaseRadialBlocks :=
    obligations.sourceStatement.formulaShape.usesSamePhaseRadialBlocks
  mixedResidualIsBuiltFromExactBlocks :=
    obligations.mixedPhaseRadialExpansionExact ∧
      obligations.mixedTransportRadialExpansionExact ∧
      obligations.residualUsesOnlyExactMixedBlocks
  projectedHqqPenaltyHasDampingSignAtSource :=
    obligations.hqqEqualsSecondConfigurationHessian ∧
      obligations.projectedHqqPenaltySignProvedFromSecondResponse
  divergenceFluxBeforeIntegrationAtSource :=
    obligations.fluxWrittenAsDivergenceBeforeIntegration
  residualMinusPenaltyPlusFluxSignConvention :=
    obligations.sourceStatement.sourceManuscriptUsesResidualMinusPenaltyPlusFluxConvention ∧
      obligations.residualMinusPenaltyPlusFluxEqualityProved
  noFirstResponseOrThermodynamicReplacementAtSource :=
    obligations.noFirstResponseSubstitutionInProof ∧
      obligations.noThermodynamicHessianSubstitutionInProof
  noPeriodicCancellationUsedInPointwiseProof :=
    obligations.fluxWrittenAsDivergenceBeforeIntegration
  noContinuationCriterionUsedInPointwiseProof :=
    obligations.noNavierStokesContinuationCriterionInProof

/-- Extract the four-term equality audit from a generalized-forces source
theorem target.  This still does not prove the theorem; it records that the
source theorem's equality has exactly the term shape later imported by the
Navier-Stokes route. -/
def forcesLocalPointwiseFourTermEqualityAuditOfTheorem
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target) :
    ForcesLocalPointwiseFourTermEqualityAudit sourceTheorem where
  formulaShape := sourceTheorem.formulaShape
  sameFormulaShapeAsSourceTheorem :=
    sourceTheorem.formulaShape.usesSamePhaseRadialBlocks
  lhsIsStretchingDensitySlot :=
    sourceTheorem.formulaShape.stretchingDensitySlotNamed ∧
      sourceTheorem.pointwiseEqualityProvedAtSource
  rhsResidualIsExactMixedBlockSlot :=
    sourceTheorem.formulaShape.mixedResidualSlotNamed ∧
      sourceTheorem.mixedResidualIsBuiltFromExactBlocks
  rhsPenaltyIsProjectedHqqDampingSlot :=
    sourceTheorem.formulaShape.hqqPenaltySlotNamed ∧
      sourceTheorem.projectedHqqPenaltyHasDampingSignAtSource
  rhsFluxIsPreIntegrationDivergenceSlot :=
    sourceTheorem.formulaShape.divergenceFluxSlotNamedBeforeIntegration ∧
      sourceTheorem.divergenceFluxBeforeIntegrationAtSource
  equalityHasResidualMinusPenaltyPlusFluxShape :=
    sourceTheorem.residualMinusPenaltyPlusFluxSignConvention ∧
      sourceTheorem.formulaShape.minusHqqPenaltySignConventionNamed
  noFirstResponseOrThermodynamicReplacement :=
    sourceTheorem.noFirstResponseOrThermodynamicReplacementAtSource ∧
      sourceTheorem.formulaShape.excludesFirstResponseOrThermodynamicReplacement
  noPeriodicCancellationOrContinuationCriterion :=
    sourceTheorem.noPeriodicCancellationUsedInPointwiseProof ∧
      sourceTheorem.noContinuationCriterionUsedInPointwiseProof ∧
      sourceTheorem.formulaShape.pointwiseBeforeIntegrationNotIntegratedIdentity

/-- Extract the ordered source proof queue from a source theorem target.  This
does not prove the source theorem; it records the local proof order that must
be respected before the downstream Navier-Stokes route imports the equality. -/
def forcesLocalPointwiseIdentitySourceProofQueueOfTheorem
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    (sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target) :
    ForcesLocalPointwiseIdentitySourceProofQueue sourceTheorem where
  responseBlocksBeforeFormulaSlots :=
    sourceTheorem.equalityUsesSamePhaseRadialBlocks ∧
      sourceTheorem.formulaShape.usesSamePhaseRadialBlocks
  formulaSlotsBeforeEquality :=
    sourceTheorem.formulaShape.stretchingDensitySlotNamed ∧
      sourceTheorem.formulaShape.mixedResidualSlotNamed ∧
      sourceTheorem.formulaShape.hqqPenaltySlotNamed ∧
      sourceTheorem.formulaShape.minusHqqPenaltySignConventionNamed ∧
      sourceTheorem.formulaShape.divergenceFluxSlotNamedBeforeIntegration
  mixedResidualBeforeEquality :=
    sourceTheorem.mixedResidualIsBuiltFromExactBlocks ∧
      sourceTheorem.formulaShape.mixedResidualSlotNamed
  hqqPenaltyBeforeEquality :=
    sourceTheorem.projectedHqqPenaltyHasDampingSignAtSource ∧
      sourceTheorem.formulaShape.hqqPenaltySlotNamed
  divergenceFluxBeforeEquality :=
    sourceTheorem.divergenceFluxBeforeIntegrationAtSource ∧
      sourceTheorem.formulaShape.divergenceFluxSlotNamedBeforeIntegration
  residualMinusPenaltyPlusFluxBeforeEquality :=
    sourceTheorem.residualMinusPenaltyPlusFluxSignConvention ∧
      sourceTheorem.formulaShape.minusHqqPenaltySignConventionNamed
  noPeriodicCancellationBeforePointwiseEquality :=
    sourceTheorem.noPeriodicCancellationUsedInPointwiseProof ∧
      sourceTheorem.formulaShape.pointwiseBeforeIntegrationNotIntegratedIdentity
  noContinuationCriterionBeforePointwiseEquality :=
    sourceTheorem.noContinuationCriterionUsedInPointwiseProof ∧
      sourceTheorem.formulaShape.noContinuationCriterionInFormulaShape
  sourceEqualityAfterAllLocalGates :=
    sourceTheorem.pointwiseEqualityProvedAtSource ∧
      sourceTheorem.equalityUsesSamePhaseRadialBlocks ∧
      sourceTheorem.mixedResidualIsBuiltFromExactBlocks ∧
      sourceTheorem.projectedHqqPenaltyHasDampingSignAtSource ∧
      sourceTheorem.divergenceFluxBeforeIntegrationAtSource ∧
      sourceTheorem.residualMinusPenaltyPlusFluxSignConvention ∧
      sourceTheorem.noFirstResponseOrThermodynamicReplacementAtSource ∧
      sourceTheorem.noPeriodicCancellationUsedInPointwiseProof ∧
      sourceTheorem.noContinuationCriterionUsedInPointwiseProof

/-- Source-side production audit for the Navier-Stokes `H_qq` pointwise input.
It packages the analytic-obligation set, the produced source theorem, the
four-term equality audit, and the ordered source proof queue in one object, so
the downstream Navier-Stokes transfer can depend on a single source-production
boundary rather than on an opaque pointwise equality. -/
structure ForcesLocalPointwiseSourceProductionAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) where
  hqqDerivativeAudit : SourceSecondConfigurationHqqAudit obligations
  sourceTheorem : ForcesLocalPointwiseIdentitySourceTheorem target
  fourTermAudit : ForcesLocalPointwiseFourTermEqualityAudit sourceTheorem
  sourceProofQueue : ForcesLocalPointwiseIdentitySourceProofQueue sourceTheorem
  hqqDerivativeAuditBeforeSourceTheorem : Prop
  hqqDerivativeAuditFeedsPenaltyQueue : Prop
  termwiseAnalyticSlotsAvailableBeforeEquality : Prop
  sourceTheoremProducedFromAnalyticObligations : Prop
  fourTermAuditProducedFromSourceTheorem : Prop
  sourceProofQueueProducedFromSourceTheorem : Prop
  analyticGateClosedBeforeSourceImport : Prop
  noProxyReplacementInSourceProduction : Prop

/-- Build the source-production audit from the generalized-forces analytic
obligation package.  The equality still lives in
`residualMinusPenaltyPlusFluxEqualityProved`; this constructor only records
that the source theorem, four-term audit, and source proof queue all descend
from that named analytic proof surface. -/
def forcesLocalPointwiseSourceProductionAuditOfAnalyticObligations
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    (obligations : ForcesLocalPointwiseAnalyticObligationSet statement) :
    ForcesLocalPointwiseSourceProductionAudit obligations where
  hqqDerivativeAudit :=
    sourceSecondConfigurationHqqAuditOfAnalyticObligations obligations
  sourceTheorem :=
    forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations obligations
  fourTermAudit :=
    forcesLocalPointwiseFourTermEqualityAuditOfTheorem
      (forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations obligations)
  sourceProofQueue :=
    forcesLocalPointwiseIdentitySourceProofQueueOfTheorem
      (forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations obligations)
  hqqDerivativeAuditBeforeSourceTheorem :=
    sourceSecondConfigurationHqqAuditGates
      (sourceSecondConfigurationHqqAuditOfAnalyticObligations obligations)
  hqqDerivativeAuditFeedsPenaltyQueue :=
    (sourceSecondConfigurationHqqAuditOfAnalyticObligations obligations).hqqEqualsSecondConfigurationHessian ∧
      (sourceSecondConfigurationHqqAuditOfAnalyticObligations obligations).hqqPenaltySlotIsSecondResponseSlot ∧
      (sourceSecondConfigurationHqqAuditOfAnalyticObligations obligations).projectedPenaltySignUsesSecondResponse ∧
      (forcesLocalPointwiseIdentitySourceProofQueueOfTheorem
        (forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations obligations)).hqqPenaltyBeforeEquality
  termwiseAnalyticSlotsAvailableBeforeEquality :=
    obligations.mixedPhaseRadialExpansionExact ∧
      obligations.mixedTransportRadialExpansionExact ∧
      obligations.residualUsesOnlyExactMixedBlocks ∧
      obligations.hqqEqualsSecondConfigurationHessian ∧
      obligations.projectedHqqPenaltySignProvedFromSecondResponse ∧
      obligations.fluxWrittenAsDivergenceBeforeIntegration ∧
      obligations.scalarResidualMinusPenaltyFluxAssemblyAvailable
  sourceTheoremProducedFromAnalyticObligations :=
    obligations.residualMinusPenaltyPlusFluxEqualityProved ∧
      obligations.hqqEqualsSecondConfigurationHessian ∧
      obligations.projectedHqqPenaltySignProvedFromSecondResponse ∧
      obligations.scalarResidualMinusPenaltyFluxAssemblyAvailable
  fourTermAuditProducedFromSourceTheorem :=
    (forcesLocalPointwiseFourTermEqualityAuditOfTheorem
      (forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations obligations)).equalityHasResidualMinusPenaltyPlusFluxShape
  sourceProofQueueProducedFromSourceTheorem :=
    (forcesLocalPointwiseIdentitySourceProofQueueOfTheorem
      (forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations obligations)).sourceEqualityAfterAllLocalGates
  analyticGateClosedBeforeSourceImport :=
    forcesLocalPointwiseAnalyticObligationGate obligations
  noProxyReplacementInSourceProduction :=
    obligations.noFirstResponseSubstitutionInProof ∧
      obligations.noThermodynamicHessianSubstitutionInProof ∧
      obligations.noGaussianPrototypeSubstitutionInProof ∧
      obligations.noNavierStokesContinuationCriterionInProof

/-- Extract the produced generalized-forces pointwise source theorem from the
source-production audit. -/
def sourceTheoremOfForcesLocalPointwiseSourceProductionAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (audit : ForcesLocalPointwiseSourceProductionAudit obligations) :
    ForcesLocalPointwiseIdentitySourceTheorem target :=
  audit.sourceTheorem

/-- Extract the source-side second-configuration derivative audit from the
source-production audit. -/
def hqqDerivativeAuditOfForcesLocalPointwiseSourceProductionAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (audit : ForcesLocalPointwiseSourceProductionAudit obligations) :
    SourceSecondConfigurationHqqAudit obligations :=
  audit.hqqDerivativeAudit

/-- Extract the source-production gate that the second-configuration `H_qq`
derivative audit feeds the ordered damping-penalty slot before equality
assembly. -/
def hqqDerivativeFeedsPenaltyQueueOfForcesLocalPointwiseSourceProductionAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (audit : ForcesLocalPointwiseSourceProductionAudit obligations) : Prop :=
  audit.hqqDerivativeAuditFeedsPenaltyQueue

/-- Combined production gates required before the source equality can be
imported into the Navier-Stokes pointwise transfer. -/
def sourceProductionGatesOfForcesLocalPointwiseAudit
    {H : ExactClosureResponseHierarchy.{u}}
    {target : ForcesLocalStretchingIdentityTarget H}
    {statement : ForcesSourceManuscriptHqqTargetStatement target}
    {obligations : ForcesLocalPointwiseAnalyticObligationSet statement}
    (audit : ForcesLocalPointwiseSourceProductionAudit obligations) : Prop :=
  audit.hqqDerivativeAuditBeforeSourceTheorem ∧
    sourceSecondConfigurationHqqAuditGates audit.hqqDerivativeAudit ∧
    audit.hqqDerivativeAuditFeedsPenaltyQueue ∧
    audit.termwiseAnalyticSlotsAvailableBeforeEquality ∧
    audit.sourceTheoremProducedFromAnalyticObligations ∧
    audit.fourTermAuditProducedFromSourceTheorem ∧
    audit.sourceProofQueueProducedFromSourceTheorem ∧
    audit.analyticGateClosedBeforeSourceImport ∧
    audit.noProxyReplacementInSourceProduction

/-!
## Archived particle ledger

The exploratory particle/excitation ledger that used to continue from this point
now lives at `papers/generalized-forces/archive/GeneralizedForces.full-ledger-archive.lean`.
The active generalized-forces module stops at the response-calculus source layer.
Particle-specific theorem targets live in `Drk.Papers.ParticleExcitations`.
-/

end GeneralizedForces
end Drk
