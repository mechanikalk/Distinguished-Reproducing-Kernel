import Drk.Papers.NoFreeParameters.QuaternionicGeneratorContraction
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
A direct finite obstruction to replacing the complex coefficient in the
compact cubic kernel by a FULL quaternionic coefficient and keeping the
same pointwise cube. Seven strictly interior labels give negative Gram energy.
This rules out that literal extension as a positive reproducing kernel, even
after taking its real part. It does not assert that every quaternionic DRK
candidate is required to use this polynomial or supplies this coefficient
identification. No metric, measure or normalization is changed in the test.
-/

noncomputable section
namespace Drk.FPL.QuaternionicCubicPositivity

open Quaternion QuaternionicGeneratorContraction
open scoped BigOperators InnerProductSpace

local notation "ℍ" => Quaternion ℝ

/-- The origin and the six opposite imaginary half-axis labels. -/
-- Review role: SUPPORT | QuaternionicCubicPositivity.probe
def probe : Fin 7 → ℍ :=
  ![0, (1 / 2 : ℝ) • iUnit, (-1 / 2 : ℝ) • iUnit,
    (1 / 2 : ℝ) • jUnit, (-1 / 2 : ℝ) • jUnit,
    (1 / 2 : ℝ) • kUnit, (-1 / 2 : ℝ) • kUnit]

-- Review role: SUPPORT | QuaternionicCubicPositivity.coefficient
def coefficient : Fin 7 → ℝ := ![-6, 1, 1, 1, 1, 1, 1]

/-- The literal pointwise power, retaining every quaternionic coefficient. -/
-- Review role: SUPPORT | QuaternionicCubicPositivity.powerKernel
def powerKernel (p : ℕ) (q r : ℍ) : ℍ := (1 + q * star r) ^ p

-- Review role: SUPPORT | QuaternionicCubicPositivity.energy
def energy (p : ℕ) : ℝ :=
  ∑ a, ∑ b, coefficient a * coefficient b * (powerKernel p (probe a) (probe b)).re

/-- Every probe is strictly inside the unit ball. -/
-- Review role: MAIN | QuaternionicCubicPositivity.probes_inside
theorem probes_inside (a : Fin 7) : Quaternion.normSq (probe a) < 1 := by
  fin_cases a <;> norm_num [probe, iUnit, jUnit, kUnit, Quaternion.normSq_def']

/-- The same coefficients lie in a zero-energy relation for the valid linear
evaluation kernel. Positivity fails only when the pointwise power is taken. -/
-- Review role: MAIN | QuaternionicCubicPositivity.linear_energy
theorem linear_energy : energy 1 = 0 := by
  norm_num [energy, powerKernel, probe, coefficient, iUnit, jUnit, kUnit,
    Fin.sum_univ_succ]

/-- Exact negative energy of the seven-label cubic test. -/
-- Review role: MAIN | QuaternionicCubicPositivity.cubic_energy
theorem cubic_energy : energy 3 = -(9 / 4 : ℝ) := by
  norm_num [energy, powerKernel, probe, coefficient, iUnit, jUnit, kUnit,
    Fin.sum_univ_succ, pow_succ]

/-- No real Hilbert-space section family can have these exact cubic pairings.
In particular a reproducing-kernel realization with this real Gram is impossible. -/
-- Review role: MAIN | QuaternionicCubicPositivity.no_gram_realization
theorem no_gram_realization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin 7 → E)
    (hgram : ∀ a b, ⟪v a, v b⟫_ℝ = (powerKernel 3 (probe a) (probe b)).re) : False := by
  have hpos := real_inner_self_nonneg (x := ∑ a, coefficient a • v a)
  rw [sum_inner] at hpos
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right] at hpos
  simp_rw [hgram, ← mul_assoc] at hpos
  change 0 ≤ energy 3 at hpos
  rw [cubic_energy] at hpos
  norm_num at hpos

end Drk.FPL.QuaternionicCubicPositivity
