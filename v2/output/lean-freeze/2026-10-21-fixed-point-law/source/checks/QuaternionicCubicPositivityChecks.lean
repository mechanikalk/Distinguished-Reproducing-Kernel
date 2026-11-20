import Drk.Papers.NoFreeParameters.QuaternionicCubicPositivity
import Drk.Papers.NoFreeParameters.KernelJetCarrier

noncomputable section
set_option maxHeartbeats 800000
open Quaternion
open Drk.FPL.QuaternionicCubicPositivity Drk.FPL.QuaternionicGeneratorContraction
open scoped BigOperators InnerProductSpace

-- The full probe set is interior; the failure does not use boundary poles.
example (a : Fin 7) : Quaternion.normSq (probe a) < 1 := probes_inside a

-- Both the constant and first-order moments cancel in the same finite test.
example : (∑ a, coefficient a) = 0 ∧ (∑ a, coefficient a • probe a) = 0 := by
  constructor
  · norm_num [coefficient, Fin.sum_univ_succ]
  · apply Quaternion.ext <;>
      norm_num [coefficient, probe, iUnit, jUnit, kUnit, Fin.sum_univ_succ]

example : energy 1 = 0 ∧ energy 3 < 0 := by
  rw [linear_energy, cubic_energy]
  norm_num

-- Squaring already fails: pointwise quaternionic powers do not inherit the
-- scalar complex Schur-product positivity argument.
example : energy 2 = -(3 / 4 : ℝ) := by
  norm_num [energy, powerKernel, probe, coefficient, iUnit, jUnit, kUnit,
    Fin.sum_univ_succ, pow_succ]

-- The literal inverse-cubic noncompact trial fails on the SAME interior
-- probes too. This is a formula test, not a classification of all H kernels.
private def inverseEnergy : ℝ :=
  ∑ a, ∑ b, coefficient a * coefficient b *
    ((((1 - probe a * star (probe b)) ^ 3)⁻¹ : Quaternion ℝ).re)

private theorem inverseEnergy_value : inverseEnergy = -(13533172 / 5527125 : ℝ) := by
  norm_num [inverseEnergy, probe, coefficient, iUnit, jUnit, kUnit,
    Fin.sum_univ_succ, Quaternion.inv_def, Quaternion.normSq_def', pow_succ]

example : inverseEnergy < 0 := by rw [inverseEnergy_value]; norm_num

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 7 → E)
    (hgram : ∀ a b, ⟪v a, v b⟫_ℝ =
      ((((1 - probe a * star (probe b)) ^ 3)⁻¹ : Quaternion ℝ).re)) : False := by
  have hpos := real_inner_self_nonneg (x := ∑ a, coefficient a • v a)
  rw [sum_inner] at hpos
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hgram,
    ← mul_assoc] at hpos
  change 0 ≤ inverseEnergy at hpos
  rw [inverseEnergy_value] at hpos
  norm_num at hpos

-- Positive control: the SAME real labels in the existing complex chart,
-- evaluated by its actual scalar cubic, give positive energy instead.
private def complexProbe (a : Fin 7) : Fin 2 → ℂ :=
  ![⟨(probe a).re, (probe a).imI⟩, ⟨(probe a).imJ, (probe a).imK⟩]

example : (∑ a, ∑ b, coefficient a * coefficient b *
    (Drk.FPL.KernelJetCarrier.kernel true 3 (complexProbe a) (complexProbe b)).re) =
      (3 / 4 : ℝ) := by
  norm_num [coefficient, complexProbe, probe, iUnit, jUnit, kUnit,
    Drk.FPL.KernelJetCarrier.kernel, Drk.FPL.KernelJetCarrier.overlap,
    Fin.sum_univ_succ, pow_succ]

#print axioms probes_inside
#print axioms linear_energy
#print axioms cubic_energy
#print axioms no_gram_realization
