/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Copyright (c) 2022 Kevin H. Wilson. All rights reserved.
Copyright (c) 2022 Dylan MacKenzie. All rights reserved.
Copyright (c) 2023 David Loeffler. All rights reserved.
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under the Apache 2.0 license as described in MATHLIB-LICENSE.
Authors of the source files include Anatole Dedecker, Bhavik Mehta, Kevin H. Wilson,
Alastair Irving, Dylan MacKenzie, David Loeffler, Mantas Bakšys and Yaël Dillies.

Lemmas used by the smoothed Wiener–Ikehara proof, adapted to Lean 4.29.1 from
leanprover-community/mathlib4 commit 4e3e35e1776720305136144319b8f5a7b9501796.
Sources: MeasureTheory/Integral/IntegralEqImproper, Analysis/SpecialFunctions/ImproperIntegrals,
Analysis/SumIntegralComparisons, Algebra/BigOperators/Module and Algebra/Order/Chebyshev.
-/
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem integrable_comp_exp (g : ℝ → E) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integrableOn_comp_log_Ioi_zero (g : ℝ → E) :
    IntegrableOn (fun x ↦ x⁻¹ • g (log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp (fun x ↦ x⁻¹ • g (log x))).symm

theorem integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x ↦ (1 + (b * x) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)

open intervalIntegral
variable {x₀ : ℝ} {a : ℕ} {f : ℝ → ℝ}


private theorem intervalIntegrable_subset_of_integrableOn
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a)))
    (k : ℕ) (hk : k + 1 ≤ a) : IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
  refine (hfi.mono_set ?_).intervalIntegrable
  rw [uIcc_of_le (by simp)]
  apply Icc_subset_Icc <;> simp [-Nat.cast_add, hk]

theorem AntitoneOn.sum_le_integral_of_integrableOn (hf : AntitoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ .range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x :=
  have hii := intervalIntegrable_subset_of_integrableOn hfi
  calc
  _ = ∑ i ∈ .range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
  _ ≤ ∑ i ∈ .range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
    gcongr with i hi
    rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
    have := hii _ hi
    rify at hi this ⊢
    exact integral_mono_on_of_le_Ioo (by simp) (by simp) this fun _ _ ↦ by apply hf <;> grind
  _ = _ := by
    convert sum_integral_adjacent_intervals hii
    simp [-Nat.cast_add]

namespace Finset
section
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (f : ℕ → R) (g : ℕ → M) (n : ℕ)


theorem sum_range_by_parts' :
    ∑ i ∈ range n, f i • g i =
      (∑ i ∈ range n, f i) • g (n - 1) -
        ∑ i ∈ range (n - 1), (∑ j ∈ range (i + 1), f j) • (g (i + 1) - g i) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ (f := fun i ↦ f i • g i), ih]
      simp only [sum_range_succ, smul_sub, add_smul]
      abel

end
variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] {n : ℕ} {f c g : ℕ → R}


theorem sum_mul_le_sum_mul_of_sum_range_le
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i) (hg₀ : 0 ≤ g)
    (hg : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by simpa [sub_nonneg] using hfc k hk
  simp_rw [← sub_mul, ← smul_eq_mul, sum_range_by_parts' (fun i ↦ c i - f i) g n, smul_eq_mul]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hD n le_rfl) (hg₀ (n - 1)))
  have hi' : i < n - 1 := mem_range.1 hi
  exact mul_nonpos_of_nonneg_of_nonpos (hD (i + 1) (by lia))
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by lia)) (Set.mem_Iio.2 (by lia)) (Nat.le_succ i)))

end Finset

#print axioms integrable_comp_exp
#print axioms integrableOn_comp_log_Ioi_zero
#print axioms integrable_inv_one_add_mul_sq
#print axioms AntitoneOn.sum_le_integral_of_integrableOn
#print axioms Finset.sum_range_by_parts'
#print axioms Finset.sum_mul_le_sum_mul_of_sum_range_le
