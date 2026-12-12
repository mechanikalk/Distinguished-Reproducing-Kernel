import Drk.Papers.NoFreeParameters.CompactCubicQuotientMetric
import Drk.Papers.NoFreeParameters.CompactCubicEvaluationCommutant
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
The evaluation-insertion family used by the full cubic commutant calculation
is identified with E*E in the feature metric calculated from the SAME literal
compact kernel. All ten coefficients are retained; no independent Hilbert
metric, measure, or correction to the return is introduced.

These are actual-carrier identities. They do not supply a candidate's common
carrier, evaluation-family covariance, or extension over an H/O compact base.
The positive local Gram operator is not the Hamiltonian of the return.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicEvaluationAdjoint

open CompactCubicSections CompactCubicQuotientMetric
open CompactCubicEvaluationCommutant CompactCubicKernelLift
open scoped InnerProductSpace

/-- The whole actual section carrier in its calculated kernel feature metric. -/
-- Review role: SUPPORT | CompactCubicEvaluationAdjoint.carrierFeature
def carrierFeature : sectionSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 10) :=
  coordinateEquiv.symm.trans feature

/-- Actual kernel section represented in the maintained-kernel feature metric. -/
-- Review role: SUPPORT | CompactCubicEvaluationAdjoint.kernelFeature
def kernelFeature (z : Vec) : EuclideanSpace ℂ (Fin 10) :=
  feature (kernelCoefficients z)

/-- The actual evaluation functional after the derived feature identification. -/
-- Review role: SUPPORT | CompactCubicEvaluationAdjoint.evaluation
def evaluation (z : Vec) : EuclideanSpace ℂ (Fin 10) →L[ℂ] ℂ :=
  innerSL ℂ (kernelFeature z)

/-- The algebraic local energy, transported through the actual feature map. -/
-- Review role: SUPPORT | CompactCubicEvaluationAdjoint.featureEnergy
def featureEnergy (z : Vec) :
    EuclideanSpace ℂ (Fin 10) →L[ℂ] EuclideanSpace ℂ (Fin 10) :=
  LinearMap.toContinuousLinearMap (carrierFeature.conj (energy z))

-- Review role: BRIDGE | CompactCubicEvaluationAdjoint.carrier_kernel
theorem carrier_kernel (z : Vec) : carrierFeature (kernelVector z) = kernelFeature z := by
  change feature (coordinateEquiv.symm (kernelVector z)) = feature (kernelCoefficients z)
  congr 1
  apply coordinateEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact kernelSection_eq_synthesis z

/-- This functional evaluates every actual section, not only coherent vectors. -/
-- Review role: MAIN | CompactCubicEvaluationAdjoint.evaluation_section
theorem evaluation_section (z : Vec) (f : sectionSpace) :
    evaluation z (carrierFeature f) = (f : Vec → ℂ) z := by
  change inner ℂ (feature (kernelCoefficients z))
    (feature (coordinateEquiv.symm f)) = _
  rw [feature_reproducing]
  change (coordinateEquiv (coordinateEquiv.symm f) : Vec → ℂ) z = _
  rw [LinearEquiv.apply_symm_apply]

/-- The conjugated actual operator is the literal rank-one evaluation energy. -/
-- Review role: MAIN | CompactCubicEvaluationAdjoint.featureEnergy_apply
theorem featureEnergy_apply (z : Vec) (v : EuclideanSpace ℂ (Fin 10)) :
    featureEnergy z v = inner ℂ (kernelFeature z) v • kernelFeature z := by
  change carrierFeature (energy z (carrierFeature.symm v)) = _
  change carrierFeature (((carrierFeature.symm v : sectionSpace) : Vec → ℂ) z •
    kernelVector z) = _
  rw [map_smul, carrier_kernel, ← evaluation_section z (carrierFeature.symm v),
    LinearEquiv.apply_symm_apply]
  rfl

/-- Its adjoint factorization is calculated with the original kernel metric. -/
-- Review role: MAIN | CompactCubicEvaluationAdjoint.featureEnergy_eq_adjoint
theorem featureEnergy_eq_adjoint (z : Vec) :
    featureEnergy z = (evaluation z).adjoint.comp (evaluation z) := by
  ext v
  rw [featureEnergy_apply]
  simp [evaluation, ContinuousLinearMap.adjoint_innerSL_apply]

-- Review role: BRIDGE | CompactCubicEvaluationAdjoint.featureEnergy_self_adjoint
theorem featureEnergy_self_adjoint (z : Vec) :
    (featureEnergy z).adjoint = featureEnergy z := by
  simp [featureEnergy_eq_adjoint]

/-- The full quadratic evaluation energy is exactly the squared scalar value. -/
-- Review role: MAIN | CompactCubicEvaluationAdjoint.featureEnergy_inner
theorem featureEnergy_inner (z : Vec) (v : EuclideanSpace ℂ (Fin 10)) :
    inner ℂ v (featureEnergy z v) = (‖evaluation z v‖ ^ 2 : ℝ) := by
  rw [featureEnergy_eq_adjoint, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

-- Review role: BRIDGE | CompactCubicEvaluationAdjoint.featureEnergy_nonnegative
theorem featureEnergy_nonnegative (z : Vec) (v : EuclideanSpace ℂ (Fin 10)) :
    0 ≤ (inner ℂ v (featureEnergy z v)).re := by
  rw [featureEnergy_inner]
  exact sq_nonneg _

/-- The actual local energy and actual evaluation define the same radical. -/
-- Review role: MAIN | CompactCubicEvaluationAdjoint.featureEnergy_ker
theorem featureEnergy_ker (z : Vec) :
    (featureEnergy z).ker = (evaluation z).ker := by
  rw [featureEnergy_eq_adjoint]
  exact (evaluation z).ker_adjoint_comp_self

/-- Transferring back gives the precise nullspace of the algebraic family
whose real commutant and connected transport were calculated. -/
-- Review role: MAIN | CompactCubicEvaluationAdjoint.energy_zero_iff
theorem energy_zero_iff (z : Vec) (f : sectionSpace) :
    energy z f = 0 ↔ (f : Vec → ℂ) z = 0 := by
  have h : featureEnergy z (carrierFeature f) = 0 ↔
      evaluation z (carrierFeature f) = 0 := by
    change carrierFeature f ∈ (featureEnergy z).ker ↔
      carrierFeature f ∈ (evaluation z).ker
    rw [featureEnergy_ker]
  rw [evaluation_section] at h
  change carrierFeature (energy z (carrierFeature.symm (carrierFeature f))) = 0 ↔ _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  constructor
  · intro hz
    apply h.mp
    rw [hz, map_zero]
  · intro he
    apply carrierFeature.injective
    rw [map_zero]
    exact h.mpr he

local instance : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 10)) :=
  InnerProductSpace.rclikeToReal ℂ _

/-- Restricting this complex evaluation to its actual two-dimensional real
value space gives the same adjoint insertion. It does not select a real scalar
contact component or replace the kernel metric. -/
-- Review role: MAIN | CompactCubicEvaluationAdjoint.evaluation_real_adjoint
theorem evaluation_real_adjoint (z : Vec) :
    ((evaluation z).restrictScalars ℝ).adjoint =
      (ContinuousLinearMap.toSpanSingleton ℂ (kernelFeature z)).restrictScalars ℝ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro a v
  change (inner ℂ (a • kernelFeature z) v).re =
    (inner ℂ a (inner ℂ (kernelFeature z) v)).re
  simp [inner_smul_left, RCLike.inner_apply, mul_comm]

/-- The same algebraic family is the real adjoint Gram family as well.
Thus its real commutant concerns the maintained-kernel local metric. -/
-- Review role: MAIN | CompactCubicEvaluationAdjoint.featureEnergy_real_gram
theorem featureEnergy_real_gram (z : Vec) :
    (featureEnergy z).restrictScalars ℝ =
      ((evaluation z).restrictScalars ℝ).adjoint.comp
        ((evaluation z).restrictScalars ℝ) := by
  rw [evaluation_real_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  exact featureEnergy_apply z v

end Drk.FPL.CompactCubicEvaluationAdjoint
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
