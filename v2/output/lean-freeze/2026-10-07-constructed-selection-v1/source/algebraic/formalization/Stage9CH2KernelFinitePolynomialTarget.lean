import Mathlib.Data.Complex.Basic

/-!
# Stage 9 CH2 Kernel, Finite, And Polynomial Target

This file names the kernel-extension and finite-Hermitian theorem laws, plus
the remaining polynomial-catalogue and manuscript-structure targets.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

inductive CH2FinalTarget where
  | kernelAutomorphy
  | finiteHermitianStandaloneTheorem
  | polynomialIdentityCatalogue
  | formalizationExpansion
  | manuscriptTheoremNarrative
deriving DecidableEq, Repr

inductive CH2FinalTargetKind where
  | analyticKernel
  | finiteIncidence
  | algebraicIdentity
  | formalization
  | exposition
deriving DecidableEq, Repr

inductive CH2KernelExtensionLaw where
  | automorphyFactorCovariance
  | leftNormalizedCancellation
  | phaseContrastCovariance
  | ballLiftBoundaryLimit
  | heisenbergBoundaryKernelLimit
  | boundaryCrossRatioCompatibility
  | boundaryCartanPhaseCompatibility
deriving DecidableEq, Repr

inductive CH2FiniteHermitianLaw where
  | boundaryCount
  | chainLabelCount
  | rowCount
  | columnCount
  | uniqueChain
  | unitalParameters
deriving DecidableEq, Repr

inductive CH2PolynomialIdentity where
  | twoPointGram
  | threePointGram
  | triangleConstraint
  | cyclicSpreadNumerator
  | pythagorasSpecialization
  | idealChainTest
  | crossRatioEndpointSymmetry
  | chainIncidenceTangency
  | uniqueChainPole
  | bisectorEquation
  | spinalSphereEquation
  | kernelAutomorphyIdentity
  | finiteNormFiberEquation
  | finiteIncidenceDoubleCount
deriving DecidableEq, Repr

inductive CH2FormalizationExpansionLaw where
  | stage5APIExpanded
  | stage6CovarianceProofLayer
  | stage7TriangleChainFamilies
  | stage8BisectorContactFamilies
  | stage9PolynomialCatalogueFamilies
  | lowLevelProofCompletionRemaining
deriving DecidableEq, Repr

def finalTargetKind : CH2FinalTarget -> CH2FinalTargetKind
  | .kernelAutomorphy => .analyticKernel
  | .finiteHermitianStandaloneTheorem => .finiteIncidence
  | .polynomialIdentityCatalogue => .algebraicIdentity
  | .formalizationExpansion => .formalization
  | .manuscriptTheoremNarrative => .exposition

theorem finiteStandalone_is_finiteIncidence :
    finalTargetKind .finiteHermitianStandaloneTheorem = .finiteIncidence := rfl

theorem kernelAutomorphy_is_analyticKernel :
    finalTargetKind .kernelAutomorphy = .analyticKernel := rfl

theorem polynomialCatalogue_is_algebraicIdentity :
    finalTargetKind .polynomialIdentityCatalogue = .algebraicIdentity := rfl

theorem manuscriptNarrative_is_exposition :
    finalTargetKind .manuscriptTheoremNarrative = .exposition := rfl

theorem formalizationExpansion_is_formalization :
    finalTargetKind .formalizationExpansion = .formalization := rfl

inductive supportsKernelLaw : CH2FinalTarget -> CH2KernelExtensionLaw -> Prop where
  | automorphyFactorCovariance :
      supportsKernelLaw .kernelAutomorphy .automorphyFactorCovariance
  | leftNormalizedCancellation :
      supportsKernelLaw .kernelAutomorphy .leftNormalizedCancellation
  | phaseContrastCovariance :
      supportsKernelLaw .kernelAutomorphy .phaseContrastCovariance
  | ballLiftBoundaryLimit :
      supportsKernelLaw .kernelAutomorphy .ballLiftBoundaryLimit
  | heisenbergBoundaryKernelLimit :
      supportsKernelLaw .kernelAutomorphy .heisenbergBoundaryKernelLimit
  | boundaryCrossRatioCompatibility :
      supportsKernelLaw .kernelAutomorphy .boundaryCrossRatioCompatibility
  | boundaryCartanPhaseCompatibility :
      supportsKernelLaw .kernelAutomorphy .boundaryCartanPhaseCompatibility

theorem kernel_has_automorphyFactorCovariance :
    supportsKernelLaw .kernelAutomorphy .automorphyFactorCovariance :=
  supportsKernelLaw.automorphyFactorCovariance

theorem kernel_has_leftNormalizedCancellation :
    supportsKernelLaw .kernelAutomorphy .leftNormalizedCancellation :=
  supportsKernelLaw.leftNormalizedCancellation

theorem kernel_has_phaseContrastCovariance :
    supportsKernelLaw .kernelAutomorphy .phaseContrastCovariance :=
  supportsKernelLaw.phaseContrastCovariance

theorem kernel_has_ballLiftBoundaryLimit :
    supportsKernelLaw .kernelAutomorphy .ballLiftBoundaryLimit :=
  supportsKernelLaw.ballLiftBoundaryLimit

theorem kernel_has_heisenbergBoundaryKernelLimit :
    supportsKernelLaw .kernelAutomorphy .heisenbergBoundaryKernelLimit :=
  supportsKernelLaw.heisenbergBoundaryKernelLimit

theorem kernel_has_boundaryCrossRatioCompatibility :
    supportsKernelLaw .kernelAutomorphy .boundaryCrossRatioCompatibility :=
  supportsKernelLaw.boundaryCrossRatioCompatibility

theorem kernel_has_boundaryCartanPhaseCompatibility :
    supportsKernelLaw .kernelAutomorphy .boundaryCartanPhaseCompatibility :=
  supportsKernelLaw.boundaryCartanPhaseCompatibility

inductive supportsFiniteHermitianLaw :
    CH2FinalTarget -> CH2FiniteHermitianLaw -> Prop where
  | boundaryCount :
      supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .boundaryCount
  | chainLabelCount :
      supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .chainLabelCount
  | rowCount :
      supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .rowCount
  | columnCount :
      supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .columnCount
  | uniqueChain :
      supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .uniqueChain
  | unitalParameters :
      supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .unitalParameters

theorem finiteHermitian_has_boundaryCount :
    supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .boundaryCount :=
  supportsFiniteHermitianLaw.boundaryCount

theorem finiteHermitian_has_chainLabelCount :
    supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .chainLabelCount :=
  supportsFiniteHermitianLaw.chainLabelCount

theorem finiteHermitian_has_rowCount :
    supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .rowCount :=
  supportsFiniteHermitianLaw.rowCount

theorem finiteHermitian_has_columnCount :
    supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .columnCount :=
  supportsFiniteHermitianLaw.columnCount

theorem finiteHermitian_has_uniqueChain :
    supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .uniqueChain :=
  supportsFiniteHermitianLaw.uniqueChain

theorem finiteHermitian_has_unitalParameters :
    supportsFiniteHermitianLaw .finiteHermitianStandaloneTheorem .unitalParameters :=
  supportsFiniteHermitianLaw.unitalParameters

inductive supportsPolynomialIdentity :
    CH2FinalTarget -> CH2PolynomialIdentity -> Prop where
  | twoPointGram :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .twoPointGram
  | threePointGram :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .threePointGram
  | triangleConstraint :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .triangleConstraint
  | cyclicSpreadNumerator :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .cyclicSpreadNumerator
  | pythagorasSpecialization :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .pythagorasSpecialization
  | idealChainTest :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .idealChainTest
  | crossRatioEndpointSymmetry :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .crossRatioEndpointSymmetry
  | chainIncidenceTangency :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .chainIncidenceTangency
  | uniqueChainPole :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .uniqueChainPole
  | bisectorEquation :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .bisectorEquation
  | spinalSphereEquation :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .spinalSphereEquation
  | kernelAutomorphyIdentity :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .kernelAutomorphyIdentity
  | finiteNormFiberEquation :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .finiteNormFiberEquation
  | finiteIncidenceDoubleCount :
      supportsPolynomialIdentity .polynomialIdentityCatalogue .finiteIncidenceDoubleCount

theorem polynomialCatalogue_has_twoPointGram :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .twoPointGram :=
  supportsPolynomialIdentity.twoPointGram

theorem polynomialCatalogue_has_threePointGram :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .threePointGram :=
  supportsPolynomialIdentity.threePointGram

theorem polynomialCatalogue_has_triangleConstraint :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .triangleConstraint :=
  supportsPolynomialIdentity.triangleConstraint

theorem polynomialCatalogue_has_cyclicSpreadNumerator :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .cyclicSpreadNumerator :=
  supportsPolynomialIdentity.cyclicSpreadNumerator

theorem polynomialCatalogue_has_pythagorasSpecialization :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .pythagorasSpecialization :=
  supportsPolynomialIdentity.pythagorasSpecialization

theorem polynomialCatalogue_has_idealChainTest :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .idealChainTest :=
  supportsPolynomialIdentity.idealChainTest

theorem polynomialCatalogue_has_crossRatioEndpointSymmetry :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .crossRatioEndpointSymmetry :=
  supportsPolynomialIdentity.crossRatioEndpointSymmetry

theorem polynomialCatalogue_has_chainIncidenceTangency :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .chainIncidenceTangency :=
  supportsPolynomialIdentity.chainIncidenceTangency

theorem polynomialCatalogue_has_uniqueChainPole :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .uniqueChainPole :=
  supportsPolynomialIdentity.uniqueChainPole

theorem polynomialCatalogue_has_bisectorEquation :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .bisectorEquation :=
  supportsPolynomialIdentity.bisectorEquation

theorem polynomialCatalogue_has_spinalSphereEquation :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .spinalSphereEquation :=
  supportsPolynomialIdentity.spinalSphereEquation

theorem polynomialCatalogue_has_kernelAutomorphyIdentity :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .kernelAutomorphyIdentity :=
  supportsPolynomialIdentity.kernelAutomorphyIdentity

theorem polynomialCatalogue_has_finiteNormFiberEquation :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .finiteNormFiberEquation :=
  supportsPolynomialIdentity.finiteNormFiberEquation

theorem polynomialCatalogue_has_finiteIncidenceDoubleCount :
    supportsPolynomialIdentity .polynomialIdentityCatalogue .finiteIncidenceDoubleCount :=
  supportsPolynomialIdentity.finiteIncidenceDoubleCount

inductive supportsFormalizationExpansion :
    CH2FinalTarget -> CH2FormalizationExpansionLaw -> Prop where
  | stage5APIExpanded :
      supportsFormalizationExpansion .formalizationExpansion .stage5APIExpanded
  | stage6CovarianceProofLayer :
      supportsFormalizationExpansion .formalizationExpansion .stage6CovarianceProofLayer
  | stage7TriangleChainFamilies :
      supportsFormalizationExpansion .formalizationExpansion .stage7TriangleChainFamilies
  | stage8BisectorContactFamilies :
      supportsFormalizationExpansion .formalizationExpansion .stage8BisectorContactFamilies
  | stage9PolynomialCatalogueFamilies :
      supportsFormalizationExpansion .formalizationExpansion .stage9PolynomialCatalogueFamilies
  | lowLevelProofCompletionRemaining :
      supportsFormalizationExpansion .formalizationExpansion .lowLevelProofCompletionRemaining

theorem formalizationExpansion_has_stage9PolynomialCatalogueFamilies :
    supportsFormalizationExpansion
      .formalizationExpansion .stage9PolynomialCatalogueFamilies :=
  supportsFormalizationExpansion.stage9PolynomialCatalogueFamilies

end UniversalHermitianClosureGeometryCH2
end Drk
