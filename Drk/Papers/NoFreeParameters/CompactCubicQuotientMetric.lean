import Drk.Papers.NoFreeParameters.CompactCubicSections
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The complete compact coefficient pairing calculated from the cubic kernel.
The retained original proofs identify evaluation and the kernel Gram matrix. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicQuotientMetric

open CompactCubicSections KernelJetCarrier
open scoped InnerProductSpace

private def weight (i : Fin 10) : ℝ := (weights i).re

private theorem weight_pos (i : Fin 10) : 0 < weight i := by
  fin_cases i <;> norm_num [weight, weights]

private theorem weight_cast (i : Fin 10) : (weight i : ℂ) = weights i := by
  fin_cases i <;> norm_num [weight, weights]

private def rootWeight (i : Fin 10) : ℂ := (Real.sqrt (weight i) : ℂ)

private theorem rootWeight_ne_zero (i : Fin 10) : rootWeight i ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (weight_pos i)))

private theorem rootWeight_sq (i : Fin 10) : rootWeight i ^ 2 = weights i := by
  rw [rootWeight, ← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt (weight_pos i)), weight_cast]

private theorem rootWeight_star (i : Fin 10) : star (rootWeight i) = rootWeight i := by
  simp [rootWeight]

/-- Full coefficient realization with the weights already calculated from K3. -/
-- Review role: SUPPORT | CompactCubicQuotientMetric.feature
def feature : (Fin 10 → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 10) where
  toFun c := WithLp.toLp 2 (fun i => c i / rootWeight i)
  invFun v i := v i * rootWeight i
  left_inv c := by
    funext i
    simp [rootWeight_ne_zero]
  right_inv v := by
    ext i
    simp [rootWeight_ne_zero]
  map_add' c d := by
    ext i
    simp [add_div]
  map_smul' a c := by
    ext i
    simp [mul_div_assoc]

/-- Evaluation is reproduced by the SAME actual kernel coefficient vector. -/
-- Review role: MAIN | CompactCubicQuotientMetric.feature_reproducing
theorem feature_reproducing (z : Vec) (c : Fin 10 → ℂ) :
    inner ℂ (feature (kernelCoefficients z)) (feature c) = synthesis c z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i, (c i / rootWeight i) * star (kernelCoefficients z i / rootWeight i)) = _
  rw [synthesis_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [kernelCoefficients, ← rootWeight_sq, star_div₀, star_mul,
    star_pow, rootWeight_star, star_star]
  field_simp [rootWeight_ne_zero]

/-- The induced complete-carrier pairing has exactly the original kernel
Gram matrix. The ten actual probe sections already span this carrier. -/
-- Review role: MAIN | CompactCubicQuotientMetric.feature_kernel_gram
theorem feature_kernel_gram (z w : Vec) :
    inner ℂ (feature (kernelCoefficients z)) (feature (kernelCoefficients w)) =
      kernel true 3 z w := by
  rw [feature_reproducing, ← kernelSection_eq_synthesis]
  rfl

end Drk.FPL.CompactCubicQuotientMetric
