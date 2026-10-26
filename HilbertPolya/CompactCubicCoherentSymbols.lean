import Drk.Papers.NoFreeParameters.CompactCubicQuotientMetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
Research layer over the immutable final paper baseline. The baseline supplies
all ten compact cubic sections and the SAME kernel feature metric. Minimal
support below reconstructs their coherent-vector lift and evaluation adjoint;
no older exploratory Drk module is imported or copied into the baseline.

Operators give two-point section-pair functions and normalized diagonal scalar
symbols. The two-point symbol is injective. Diagonal injectivity, full weighted
SU(3) covariance, and the scalar Casimir band decomposition are not asserted
by these declarations. These are scalar observables of the ten-dimensional
section representation, not all scalar L2 functions on CP2.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HilbertPolya.CompactCubicCoherentSymbols

open Drk.FPL.CompactCubicSections Drk.FPL.CompactCubicQuotientMetric
open Drk.FPL.KernelJetCarrier
open scoped InnerProductSpace

/-- Finite dimensionality comes from the baseline's calculated coordinates. -/
instance : FiniteDimensional ℂ sectionSpace := coordinateEquiv.finiteDimensional

/-- Actual coherent section, with membership proved in the baseline. -/
def kernelVector (w : Vec) : sectionSpace :=
  ⟨kernelSection true 3 w,
    kernel_sections_span_eq ▸ Submodule.subset_span (Set.mem_range_self w)⟩

/-- The baseline's calculated feature metric on actual section functions. -/
def carrierFeature : sectionSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 10) :=
  coordinateEquiv.symm.trans feature

def kernelFeature (z : Vec) : EuclideanSpace ℂ (Fin 10) :=
  feature (kernelCoefficients z)

def evaluation (z : Vec) : EuclideanSpace ℂ (Fin 10) →L[ℂ] ℂ :=
  innerSL ℂ (kernelFeature z)

/-- Exact feature identification of actual kernel sections. -/
theorem carrier_kernel (z : Vec) : carrierFeature (kernelVector z) = kernelFeature z := by
  change feature (coordinateEquiv.symm (kernelVector z)) = feature (kernelCoefficients z)
  congr 1
  apply coordinateEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact kernelSection_eq_synthesis z

/-- Actual point evaluation is the same feature inner product. -/
theorem evaluation_section (z : Vec) (f : sectionSpace) :
    evaluation z (carrierFeature f) = (f : Vec → ℂ) z := by
  change inner ℂ (feature (kernelCoefficients z))
    (feature (coordinateEquiv.symm f)) = _
  rw [feature_reproducing]
  change (coordinateEquiv (coordinateEquiv.symm f) : Vec → ℂ) z = _
  rw [LinearEquiv.apply_symm_apply]

/-- Literal compact cubic diagonal; its factor is never changed. -/
def diagonal (z : Vec) : ℝ :=
  (1 + Complex.normSq (z 0) + Complex.normSq (z 1)) ^ 3

theorem kernel_diagonal (z : Vec) : kernel true 3 z z = (diagonal z : ℂ) := by
  simp only [kernel, ite_true, overlap, Fin.sum_univ_two, diagonal]
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj]
  push_cast
  ring

/-- Evaluation followed by insertion uses the actual kernel vector. -/
def energy (w : Vec) : sectionSpace →ₗ[ℂ] sectionSpace where
  toFun f := (f : Vec → ℂ) w • kernelVector w
  map_add' f g := by simp [add_smul]
  map_smul' a f := by simp [mul_smul]

/-- The baseline's ten actual probe sections determine every operator. -/
theorem linearMap_eq_of_probe_sections (S T : sectionSpace →ₗ[ℂ] sectionSpace)
    (h : ∀ i, S (kernelVector (probe i)) = T (kernelVector (probe i))) : S = T := by
  apply (Submodule.linearMap_eq_iff_of_eq_span S T probe_sections_span_eq.symm).mpr
  rintro ⟨_, ⟨i, rfl⟩⟩
  exact h i

/-- Exact unweighted symmetry of the baseline compact cubic scalar kernel. -/
def PreservesKernel (e : Vec ≃ Vec) : Prop :=
  ∀ z w, kernel true 3 (e z) (e w) = kernel true 3 z w

private theorem preservesKernel_inverse (e : Vec ≃ Vec) (hK : PreservesKernel e) :
    PreservesKernel e.symm := by
  intro z w
  simpa using (hK (e.symm z) (e.symm w)).symm

private def functionPullback (e : Vec ≃ Vec) : (Vec → ℂ) →ₗ[ℂ] (Vec → ℂ) where
  toFun f z := (f : Vec → ℂ) (e.symm z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pullback_section (e : Vec ≃ Vec) (hK : PreservesKernel e) (w : Vec) :
    functionPullback e (kernelSection true 3 w) = kernelSection true 3 (e w) := by
  ext z
  change kernel true 3 (e.symm z) w = kernel true 3 z (e w)
  simpa using (hK (e.symm z) w).symm

private theorem pullback_mem (e : Vec ≃ Vec) (hK : PreservesKernel e)
    {f : Vec → ℂ} (hf : f ∈ sectionSpace) : functionPullback e f ∈ sectionSpace := by
  rw [← kernel_sections_span_eq] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, rfl⟩ := hf
    rw [pullback_section e hK]
    exact Submodule.subset_span ⟨e w, rfl⟩
  | zero => simp
  | add f g _ _ hf hg => simpa using Submodule.add_mem _ hf hg
  | smul a f _ hf => simpa using Submodule.smul_mem _ a hf

/-- Full section lift constructed from exact kernel symmetry; it is not a
new representation hypothesis. Weighted projective lifts are outside scope. -/
def lift (e : Vec ≃ Vec) (hK : PreservesKernel e) : sectionSpace ≃ₗ[ℂ] sectionSpace where
  toFun f := ⟨functionPullback e f, pullback_mem e hK f.property⟩
  invFun f := ⟨functionPullback e.symm f,
    pullback_mem e.symm (preservesKernel_inverse e hK) f.property⟩
  left_inv f := by apply Subtype.ext; funext z; exact congrArg (f : Vec → ℂ) (e.symm_apply_apply z)
  right_inv f := by apply Subtype.ext; funext z; exact congrArg (f : Vec → ℂ) (e.apply_symm_apply z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lift_apply (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (f : sectionSpace) (z : Vec) : (lift e hK f : Vec → ℂ) z = (f : Vec → ℂ) (e.symm z) := rfl

theorem lift_section (e : Vec ≃ Vec) (hK : PreservesKernel e) (w : Vec) :
    lift e hK (kernelVector w) = kernelVector (e w) := by
  apply Subtype.ext
  exact pullback_section e hK w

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

/-- The actual evaluation-insertion operator in the baseline feature metric. -/
theorem feature_energy_apply (z : Vec) (v : EuclideanSpace ℂ (Fin 10)) :
    featureOperator (energy z) v = inner ℂ (kernelFeature z) v • kernelFeature z := by
  change carrierFeature (energy z (carrierFeature.symm v)) = _
  change carrierFeature (((carrierFeature.symm v : sectionSpace) : Vec → ℂ) z •
    kernelVector z) = _
  rw [map_smul, carrier_kernel, ← evaluation_section z (carrierFeature.symm v),
    LinearEquiv.apply_symm_apply]
  rfl

/-- Exact E*E factorization; no independent Hilbert metric is supplied. -/
theorem feature_energy_adjoint (z : Vec) :
    featureOperator (energy z) = (evaluation z).adjoint.comp (evaluation z) := by
  ext v
  rw [feature_energy_apply]
  simp [evaluation, ContinuousLinearMap.adjoint_innerSL_apply]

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


end HilbertPolya.CompactCubicCoherentSymbols
