import Drk.Papers.NoFreeParameters.CompactCubicEvaluationAdjoint
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
Coherent symbols of operators on the full compact cubic section carrier.
The ten-dimensional carrier and its Hilbert pairing were both calculated
from the literal kernel (1 + z dot conj(w))^3. Its operator space has complex
dimension 100. This file realizes these operators as section-pair functions
and their normalized diagonal scalar symbols, using the SAME kernel metric.

The two-point symbol is injective; no diagonal-symbol injectivity or SU(3)
Casimir decomposition is assumed here. Covariance is proved for every exact
(unweighted) automorphism of the actual kernel by the already constructed
section lift. The resulting scalar functions are observables of the section
space, not a replacement of the ten-dimensional section representation by
all scalar L2 functions on CP2.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicCoherentSymbols

open CompactCubicSections CompactCubicKernelLift CompactCubicEvaluationAdjoint
open CompactCubicQuotientMetric CompactCubicEvaluationCommutant KernelJetCarrier
open scoped InnerProductSpace

/-- All complex-linear operators on the derived compact section carrier. -/
-- Review role: SUPPORT | CompactCubicCoherentSymbols.Operators
abbrev Operators := sectionSpace →ₗ[ℂ] sectionSpace

/-- The two-point symbol retains the two actual section evaluation labels. -/
-- Review role: SUPPORT | CompactCubicCoherentSymbols.twoPoint
def twoPoint (A : Operators) (z w : Vec) : ℂ :=
  (A (kernelVector w) : Vec → ℂ) z

/-- Normalization uses the positive diagonal of the SAME cubic kernel. -/
-- Review role: SUPPORT | CompactCubicCoherentSymbols.symbol
def symbol (A : Operators) (z : Vec) : ℂ :=
  twoPoint A z z / (diagonal z : ℂ)

/-- Every linear operator is continuous in the actual finite feature metric. -/
-- Review role: SUPPORT | CompactCubicCoherentSymbols.featureOperator
def featureOperator (A : Operators) :
    EuclideanSpace ℂ (Fin 10) →L[ℂ] EuclideanSpace ℂ (Fin 10) :=
  LinearMap.toContinuousLinearMap (carrierFeature.conj A)

/-- This is the 100-dimensional operator carrier of the ten-dimensional
section representation, not a new ten-dimensional scalar function space. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.operator_finrank
theorem operator_finrank : Module.finrank ℂ Operators = 100 := by
  rw [Module.finrank_linearMap, sectionSpace_finrank]

-- Review role: BRIDGE | CompactCubicCoherentSymbols.diagonal_nonzero
theorem diagonal_nonzero (z : Vec) : (diagonal z : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have h0 := Complex.normSq_nonneg (z 0)
  have h1 := Complex.normSq_nonneg (z 1)
  unfold diagonal
  positivity

/-- The section-pair formula is literally the Hilbert-space matrix element. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.twoPoint_inner
theorem twoPoint_inner (A : Operators) (z w : Vec) :
    twoPoint A z w =
      inner ℂ (kernelFeature z) (featureOperator A (kernelFeature w)) := by
  have hw : carrierFeature.symm (kernelFeature w) = kernelVector w := by
    rw [← carrier_kernel, LinearEquiv.symm_apply_apply]
  change _ = inner ℂ (kernelFeature z)
    (carrierFeature (A (carrierFeature.symm (kernelFeature w))))
  rw [hw]
  exact (evaluation_section z (A (kernelVector w))).symm

/-- Usual coherent expectation, with its normalization derived from K(z,z). -/
-- Review role: MAIN | CompactCubicCoherentSymbols.symbol_inner
theorem symbol_inner (A : Operators) (z : Vec) :
    symbol A z = inner ℂ (kernelFeature z) (featureOperator A (kernelFeature z)) /
      inner ℂ (kernelFeature z) (kernelFeature z) := by
  rw [symbol, twoPoint_inner]
  change _ = _ / inner ℂ (feature (kernelCoefficients z)) (feature (kernelCoefficients z))
  rw [feature_kernel_gram, kernel_diagonal]

-- Review role: BRIDGE | CompactCubicCoherentSymbols.twoPoint_identity
theorem twoPoint_identity (z w : Vec) :
    twoPoint LinearMap.id z w = kernel true 3 z w := rfl

-- Review role: MAIN | CompactCubicCoherentSymbols.symbol_identity
theorem symbol_identity (z : Vec) : symbol LinearMap.id z = 1 := by
  rw [symbol, twoPoint_identity, kernel_diagonal]
  exact div_self (diagonal_nonzero z)

-- Review role: BRIDGE | CompactCubicCoherentSymbols.symbol_add
theorem symbol_add (A B : Operators) (z : Vec) :
    symbol (A + B) z = symbol A z + symbol B z := by
  exact add_div _ _ _

-- Review role: BRIDGE | CompactCubicCoherentSymbols.symbol_smul
theorem symbol_smul (a : ℂ) (A : Operators) (z : Vec) :
    symbol (a • A) z = a * symbol A z := by
  exact mul_div_assoc _ _ _

/-- The two-point evaluations recover the WHOLE operator: actual kernel
sections span the carrier, and actual functions are determined pointwise. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.twoPoint_injective
theorem twoPoint_injective : Function.Injective twoPoint := by
  intro A B h
  apply linearMap_eq_of_probe_sections
  intro i
  apply Subtype.ext
  funext z
  exact congrFun (congrFun h z) (probe i)

/-- A self-adjoint actual feature operator produces a real scalar observable.
This does not identify its Casimir or prescribe its spectrum. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.symbol_real_of_self_adjoint
theorem symbol_real_of_self_adjoint (A : Operators)
    (hA : (featureOperator A).adjoint = featureOperator A) (z : Vec) :
    (symbol A z).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [symbol, twoPoint_inner]
  simp only [map_div₀, Complex.conj_ofReal]
  congr 1
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hA]

/-- The section pair |f><g| uses the actual derived feature pairing. -/
-- Review role: SUPPORT | CompactCubicCoherentSymbols.rankOne
def rankOne (f g : sectionSpace) : Operators where
  toFun h := inner ℂ (carrierFeature g) (carrierFeature h) • f
  map_add' h k := by simp [inner_add_right, add_smul]
  map_smul' a h := by simp [inner_smul_right, mul_smul]

private theorem section_inner_kernel (g : sectionSpace) (w : Vec) :
    inner ℂ (carrierFeature g) (carrierFeature (kernelVector w)) =
      star ((g : Vec → ℂ) w) := by
  rw [carrier_kernel, ← inner_conj_symm]
  exact congrArg (starRingEnd ℂ) (evaluation_section w g)

/-- Section-pair observables are products of the actual section values. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.twoPoint_rankOne
theorem twoPoint_rankOne (f g : sectionSpace) (z w : Vec) :
    twoPoint (rankOne f g) z w =
      (f : Vec → ℂ) z * star ((g : Vec → ℂ) w) := by
  change inner ℂ (carrierFeature g) (carrierFeature (kernelVector w)) *
    (f : Vec → ℂ) z = _
  rw [section_inner_kernel, mul_comm]

-- Review role: MAIN | CompactCubicCoherentSymbols.symbol_rankOne
theorem symbol_rankOne (f g : sectionSpace) (z : Vec) :
    symbol (rankOne f g) z =
      ((f : Vec → ℂ) z * star ((g : Vec → ℂ) z)) / (diagonal z : ℂ) := by
  rw [symbol, twoPoint_rankOne]

/-- The evaluation-insertion operator E_w*E_w is this very rank-one pair. -/
-- Review role: BRIDGE | CompactCubicCoherentSymbols.energy_eq_rankOne
theorem energy_eq_rankOne (w : Vec) : energy w = rankOne (kernelVector w) (kernelVector w) := by
  ext h z
  change (h : Vec → ℂ) w * (kernelVector w : Vec → ℂ) z =
    inner ℂ (carrierFeature (kernelVector w)) (carrierFeature h) *
      (kernelVector w : Vec → ℂ) z
  rw [carrier_kernel]
  rw [show inner ℂ (kernelFeature w) (carrierFeature h) = (h : Vec → ℂ) w from
    evaluation_section w h]

/-- The coherent symbol of local evaluation energy is the squared kernel
amplitude divided by its actual evaluation diagonal. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.symbol_energy
theorem symbol_energy (w z : Vec) :
    symbol (energy w) z =
      (Complex.normSq (kernel true 3 z w) : ℂ) / (diagonal z : ℂ) := by
  rw [energy_eq_rankOne, symbol_rankOne]
  change (kernel true 3 z w * star (kernel true 3 z w)) / _ = _
  rw [Complex.star_def, Complex.mul_conj]

/-- Conjugating by the constructed section transport transports both labels.
This is derived from actual kernel sections and pointwise pullback. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.twoPoint_covariant
theorem twoPoint_covariant (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (A : Operators) (z w : Vec) :
    twoPoint ((lift e hK).conj A) (e z) (e w) = twoPoint A z w := by
  have hw : (lift e hK).symm (kernelVector (e w)) = kernelVector w := by
    rw [← lift_section e hK w, LinearEquiv.symm_apply_apply]
  change (lift e hK (A ((lift e hK).symm (kernelVector (e w)))) : Vec → ℂ) (e z) = _
  rw [hw, lift_apply, e.symm_apply_apply]
  rfl

/-- Diagonal normalization is preserved by the SAME exact kernel transport. -/
-- Review role: BRIDGE | CompactCubicCoherentSymbols.diagonal_covariant
theorem diagonal_covariant (e : Vec ≃ Vec) (hK : PreservesKernel e) (z : Vec) :
    diagonal (e z) = diagonal z := by
  have h := hK z z
  rw [kernel_diagonal, kernel_diagonal] at h
  exact Complex.ofReal_injective h

/-- Exact equivariance of the normalized scalar coherent symbol. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.symbol_covariant
theorem symbol_covariant (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (A : Operators) (z : Vec) :
    symbol ((lift e hK).conj A) (e z) = symbol A z := by
  rw [symbol, twoPoint_covariant e hK, diagonal_covariant e hK]
  rfl

/-- The previously calculated quarter-phase input is an actual instance of
symbol equivariance on the full ten-dimensional section carrier. -/
-- Review role: MAIN | CompactCubicCoherentSymbols.quarter_symbol_covariant
theorem quarter_symbol_covariant (A : Operators) (z : Vec) :
    symbol (CompactCubicTransport.quarterInput.conj A) (quarterLabels z) = symbol A z := by
  rw [← lift_quarterLabels]
  exact symbol_covariant quarterLabels quarterLabels_preservesKernel A z

end Drk.FPL.CompactCubicCoherentSymbols
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
