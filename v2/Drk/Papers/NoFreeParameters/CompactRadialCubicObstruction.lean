import Drk.Papers.NoFreeParameters.QuaternionicRadialGaugeAudit
import Drk.Papers.NoFreeParameters.OctonionicCubicPositivity

/-!
The degree-zero compact scalar alternative `norm (1 + q * star r) ^ 3`
fails positive definiteness. Six REAL quaternion labels in the full compact
affine chart give exact Gram energy `-1400`. These are not asserted to be
inside a noncompact unit ball: the labels include `4` and `-4`.

The scalar kernel is defined by the actual quaternion norm. The octonionic
version uses the Euclidean Fano norm from its full squared norm, rather than
the unrelated default product/Pi norm. Its transfer uses the previously
calculated genuine quaternionic subalgebra. This excludes these exact radial
kernels, not arbitrary quaternionic or octonionic reproductive candidates.
-/

noncomputable section
namespace Drk.FPL.CompactRadialCubicObstruction

open Quaternion
open scoped BigOperators InnerProductSpace

-- Review role: SUPPORT | CompactRadialCubicObstruction.kernel
def kernel (q r : ℍ) : ℝ := ‖1 + q * star r‖ ^ 3

-- Review role: SUPPORT | CompactRadialCubicObstruction.realProbe
def realProbe : Fin 6 → ℝ := ![1 / 4, 1, 4, -4, -1, -1 / 4]

-- Review role: SUPPORT | CompactRadialCubicObstruction.probe
def probe (a : Fin 6) : ℍ := (realProbe a : ℍ)

-- Review role: SUPPORT | CompactRadialCubicObstruction.coefficient
def coefficient : Fin 6 → ℝ := ![64, -25, 1, -1, 25, -64]

-- Review role: SUPPORT | CompactRadialCubicObstruction.energy
def energy : ℝ := ∑ a, ∑ b, coefficient a * coefficient b * kernel (probe a) (probe b)

/-- Restriction is calculated from the genuine quaternion norm. -/
-- Review role: BRIDGE | CompactRadialCubicObstruction.kernel_real_labels
theorem kernel_real_labels (x y : ℝ) :
    kernel (x : ℍ) (y : ℍ) = |1 + x * y| ^ 3 := by
  have h : (1 : ℍ) + (x : ℍ) * star (y : ℍ) = ((1 + x * y : ℝ) : ℍ) := by
    simp
  rw [kernel, h, Quaternion.norm_coe, Real.norm_eq_abs]

-- Review role: MAIN | CompactRadialCubicObstruction.diagonal
theorem diagonal (q : ℍ) : kernel q q = (1 + Quaternion.normSq q) ^ 3 := by
  have h : (1 : ℍ) + q * star q = ((1 + normSq q : ℝ) : ℍ) := by
    simp [self_mul_star]
  rw [kernel, h, Quaternion.norm_coe, Real.norm_eq_abs,
    abs_of_nonneg (by have hn := Quaternion.normSq_nonneg (a := q); linarith)]

/-- The same packet has positive energy for the signed polynomial cubic. -/
-- Review role: DIAGNOSTIC | CompactRadialCubicObstruction.signed_cubic_energy
theorem signed_cubic_energy :
    (∑ a, ∑ b, coefficient a * coefficient b *
      (1 + realProbe a * realProbe b) ^ 3) = (6700 : ℝ) := by
  norm_num [coefficient, realProbe, Fin.sum_univ_succ]

-- Review role: MAIN | CompactRadialCubicObstruction.negative_energy
theorem negative_energy : energy = -1400 := by
  unfold energy probe
  simp_rw [kernel_real_labels]
  norm_num [coefficient, realProbe, Fin.sum_univ_succ]

/-- No real Hilbert section family has the SAME six-point scalar Gram. -/
-- Review role: MAIN | CompactRadialCubicObstruction.no_gram_realization
theorem no_gram_realization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin 6 → E)
    (hgram : ∀ a b, ⟪v a, v b⟫_ℝ = kernel (probe a) (probe b)) : False := by
  have h := real_inner_self_nonneg (x := ∑ a, coefficient a • v a)
  rw [sum_inner] at h
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hgram,
    ← mul_assoc] at h
  change 0 ≤ energy at h
  rw [negative_energy] at h
  norm_num at h

/-- Nonzero real endpoint gauges cannot repair this finite Gram obstruction.
The tested section vectors themselves are rescaled to remove those gauges. -/
-- Review role: MAIN | CompactRadialCubicObstruction.no_real_gauged_gram
theorem no_real_gauged_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin 6 → E) (g : Fin 6 → ℝ)
    (hg : ∀ a, g a ≠ 0)
    (hgram : ∀ a b, ⟪v a, v b⟫_ℝ = g a * g b * kernel (probe a) (probe b)) :
    False := by
  apply no_gram_realization (fun a => (g a)⁻¹ • v a)
  intro a b
  rw [real_inner_smul_left, real_inner_smul_right, hgram]
  field_simp [hg]

/-- Full octonionic Euclidean norm cubed, with its actual Fano product. -/
-- Review role: SUPPORT | CompactRadialCubicObstruction.octKernel
def octKernel (q r : OctonionicBoundaryObstruction.Horizontal) : ℝ :=
  let τ := (1, (0 : OctonionicBoundaryObstruction.Vertical)) +
    OctonionicBoundaryObstruction.octMul q (OctonionicBoundaryObstruction.octConj r)
  (Real.sqrt (τ.1 ^ 2 + OctonionicBoundaryObstruction.gram τ.2 τ.2)) ^ 3

-- Review role: BRIDGE | CompactRadialCubicObstruction.octKernel_quaternionSlice
theorem octKernel_quaternionSlice (q r : ℍ) :
    octKernel (OctonionicCircleContraction.quaternionSlice q)
      (OctonionicCircleContraction.quaternionSlice r) = kernel q r := by
  unfold octKernel
  rw [OctonionicCubicPositivity.quaternionSlice_conj,
    OctonionicCubicPositivity.quaternionSlice_product]
  have hone : (1, (0 : OctonionicBoundaryObstruction.Vertical)) =
      OctonionicCircleContraction.quaternionSlice 1 := by
    simp [OctonionicCircleContraction.quaternionSlice]
    funext i
    fin_cases i <;> rfl
  rw [hone, ← map_add]
  dsimp only
  rw [OctonionicCubicPositivity.quaternionSlice_normSq]
  rw [kernel, norm_eq_sqrt_real_inner, Quaternion.inner_self]

/-- The genuine Fano scalar norm kernel fails already at its six embedded
real labels. No associative octonion group or measure restriction is used. -/
-- Review role: MAIN | CompactRadialCubicObstruction.no_oct_gram_realization
theorem no_oct_gram_realization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin 6 → E)
    (hgram : ∀ a b, ⟪v a, v b⟫_ℝ =
      octKernel (OctonionicCircleContraction.quaternionSlice (probe a))
        (OctonionicCircleContraction.quaternionSlice (probe b))) : False := by
  apply no_gram_realization v
  intro a b
  simpa only [octKernel_quaternionSlice] using hgram a b

end Drk.FPL.CompactRadialCubicObstruction
