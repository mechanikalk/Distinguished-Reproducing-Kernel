import Drk.Papers.DistinguishedReproducingKernel
import Drk.Papers.NoFreeParameters
import Drk.Papers.Arithmetic
import Drk.Papers.Logic
import Mathlib.Tactic.Ring

/-!
# Finite Closure Symmetry on CH2

Small restart file for the finite-closure symmetry paper.

This file starts after the FPL/DRK selection of the canonical `CH^2` branch.
It records only the first finite symmetry layer:

* the upstream selected `CH^2` input;
* the rank-three homogeneous carrier and rank-two local frame;
* the shared scalar normalization;
* the compact finite symmetry named as `S(U(3) x U(2))`;
* the quotient residual scalar arithmetic.

Particle, response-row, and stable-excitation questions belong downstream.
-/

namespace Drk
namespace FiniteClosureSymmetryCH2

universe u v

/-- The selected branch supplied by the FPL/DRK proof graph.

The finite-closure paper does not reprove selection of `CH^2`; it consumes it.
The upstream FPL files own the proof that this branch is canonical. -/
structure SelectedCH2Branch where
  Branch : Type u
  branch : Branch
  CanonicalCH2 : Branch -> Prop
  NoFreeContinuousParameter : Branch -> Prop
  canonicalCH2 : CanonicalCH2 branch
  noFreeContinuousParameter : NoFreeContinuousParameter branch

/-- Structured FPL normalization data also exposes the real four-dimensional
`CH^2` branch. -/
theorem canonicalCH2_realDimensionFour
    {P : ReproductionProblem}
    (C : NoFreeParameters.CanonicalCH2NormalizationData.{u, v} P) :
    C.realDimension = 4 :=
  NoFreeParameters.CanonicalCH2NormalizationData.realDimension_eq_four C

/-- Origin of the rank-three carrier. -/
inductive CarrierOrigin where
  | homogeneousProjective
  | notYetIdentified
deriving DecidableEq, Repr

/-- Origin of the rank-two local frame. -/
inductive LocalFrameOrigin where
  | interiorEvaluation
  | notYetIdentified
deriving DecidableEq, Repr

/-- The finite geometric data attached to the selected `CH^2` branch. -/
structure CH2CarrierFrame where
  selected : SelectedCH2Branch.{u}
  Carrier : Type u
  LocalFrame : Type u
  carrierRank : Nat
  localFrameRank : Nat
  carrierRank_eq_three : carrierRank = 3
  localFrameRank_eq_two : localFrameRank = 2
  carrierOrigin : CarrierOrigin
  carrierOrigin_eq_homogeneousProjective :
    carrierOrigin = CarrierOrigin.homogeneousProjective
  localFrameOrigin : LocalFrameOrigin
  localFrameOrigin_eq_interiorEvaluation :
    localFrameOrigin = LocalFrameOrigin.interiorEvaluation

/-- Projection of the rank data forced by the selected `CH^2` carrier/frame. -/
theorem carrierFrame_ranks (D : CH2CarrierFrame.{u}) :
    D.carrierRank = 3 ∧ D.localFrameRank = 2 :=
  ⟨D.carrierRank_eq_three, D.localFrameRank_eq_two⟩

/-- Shared scalar normalization between the carrier and local frame. -/
structure SharedScalarNormalization (D : CH2CarrierFrame.{u}) where
  ScalarPhase : Type u
  carrierScalar : ScalarPhase
  localFrameScalar : ScalarPhase
  sharedScalar : ScalarPhase
  carrierScalar_eq_shared : carrierScalar = sharedScalar
  localFrameScalar_eq_shared : localFrameScalar = sharedScalar
  DeterminantOneCompatible : ScalarPhase -> ScalarPhase -> Prop
  determinantOneCompatibility :
    DeterminantOneCompatible carrierScalar localFrameScalar

/-- Compact finite closure forms tracked by this first chunk. -/
inductive CompactForm where
  | sUnitaryProduct
  | notYetIdentified
deriving DecidableEq, Repr

/-- Presentation status for the simple-factor reading. -/
inductive SimpleFactorPresentation where
  | z6Kernel
  | notYetIdentified
deriving DecidableEq, Repr

/-- Source status for the finite symmetry package. -/
inductive SymmetrySource where
  | intrinsicClosure
  | importedGaugePackage
deriving DecidableEq, Repr

/-- The compact finite closure symmetry read from the carrier/frame data.

This is intrinsic finite closure data on the selected `CH^2` branch.  It is not
an imported gauge package and it is not a particle-level quotient. -/
structure CompactFiniteClosureSymmetry where
  carrierFrame : CH2CarrierFrame.{u}
  sharedScalar : SharedScalarNormalization carrierFrame
  compactForm : CompactForm
  compactForm_eq_sUnitaryProduct : compactForm = CompactForm.sUnitaryProduct
  simpleFactorPresentation : SimpleFactorPresentation
  simpleFactorPresentation_eq_z6Kernel :
    simpleFactorPresentation = SimpleFactorPresentation.z6Kernel
  source : SymmetrySource
  source_eq_intrinsicClosure : source = SymmetrySource.intrinsicClosure

/-- The compact finite symmetry exposes the rank-three/rank-two/shared-scalar
spine used by later quotient arithmetic. -/
theorem compactFiniteClosure_spine
    (G : CompactFiniteClosureSymmetry.{u}) :
    G.carrierFrame.carrierRank = 3 ∧
      G.carrierFrame.localFrameRank = 2 ∧
      G.sharedScalar.carrierScalar = G.sharedScalar.sharedScalar ∧
      G.sharedScalar.localFrameScalar = G.sharedScalar.sharedScalar ∧
      G.sharedScalar.DeterminantOneCompatible
        G.sharedScalar.carrierScalar G.sharedScalar.localFrameScalar ∧
      G.compactForm = CompactForm.sUnitaryProduct ∧
      G.simpleFactorPresentation = SimpleFactorPresentation.z6Kernel ∧
      G.source = SymmetrySource.intrinsicClosure :=
  ⟨G.carrierFrame.carrierRank_eq_three,
    G.carrierFrame.localFrameRank_eq_two,
    G.sharedScalar.carrierScalar_eq_shared,
    G.sharedScalar.localFrameScalar_eq_shared,
    G.sharedScalar.determinantOneCompatibility,
    G.compactForm_eq_sUnitaryProduct,
    G.simpleFactorPresentation_eq_z6Kernel,
    G.source_eq_intrinsicClosure⟩

/-- Quotient-normalized residual scalar coordinate. -/
def quotientResidualScalar (A1 Y2 : ℚ) : ℚ :=
  A1 / 6 + Y2 / 2

/-- Common-denominator form of the quotient residual scalar. -/
theorem quotientResidualScalar_eq_commonDenominator (A1 Y2 : ℚ) :
    quotientResidualScalar A1 Y2 = (A1 + 3 * Y2) / 6 := by
  unfold quotientResidualScalar
  ring

/-- First quotient-descent representative for carrier triality and local-frame
texture on the shared `Z6` lattice. -/
def quotientY6Representative (triality localFrameTexture : ℚ) : ℚ :=
  -2 * triality + 3 * localFrameTexture

/-- Carrier-singlet local-frame representative used by the first matter
classes. -/
def carrierSingletLocalFrameY6 : ℚ :=
  -3

/-- Residual scalar weight after local-frame orientation `k`. -/
def quotientResidualWeight (Y6 k : ℚ) : ℚ :=
  (Y6 + 3 * k) / 6

end FiniteClosureSymmetryCH2
end Drk
