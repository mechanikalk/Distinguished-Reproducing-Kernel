/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Copyright (c) 2025 Xavier Roblot. All rights reserved.
Adapted for Lean 4.29.1 from mathlib4 commit 4e3e35e1776720305136144319b8f5a7b9501796.
Released under the Apache License, version 2.0, as described in MATHLIB-LICENSE.
Source modules: Analysis/SpecialFunctions/Exp, MeasureTheory/Integral/IntegralEqImproper,
and NumberTheory/LSeries/SumCoeff.
Authors of the source files include Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne,
Anatole Dedecker, Bhavik Mehta and Xavier Roblot.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Tactic
noncomputable section
open Filter Set Function MeasureTheory Real Finset Asymptotics
open scoped Topology
/-- If `f : ℝ → E` has compact support and vanishes near `0`, then `f ∘ exp` has compact
support. -/
theorem _root_.HasCompactSupport.comp_exp {E : Type*} [Zero E] {f : ℝ → E}
    (hf : HasCompactSupport f) (h : 0 ∉ tsupport f) : HasCompactSupport (f ∘ Real.exp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hf ⊢
  exact ⟨Real.tendsto_exp_atBot <| notMem_tsupport_iff_eventuallyEq.mp h, Real.tendsto_exp_atTop hf.2⟩

/-- If `f` vanishes in a neighborhood of `a`, then `∫ x in Ioi b, f x ∂μ = ∫ x in Ioi a, f x ∂μ`
for all `b` close enough to `a`. -/
theorem eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero {μ : Measure ℝ} {f : ℝ → ℂ} {a : ℝ} (hf : f =ᶠ[𝓝 a] 0) :
    ∀ᶠ b in 𝓝 a, ∫ x in Ioi b, f x ∂μ = ∫ x in Ioi a, f x ∂μ := by
  filter_upwards [tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc tendsto_id) _ hf] with b hb
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  simp only [indicator_apply, Set.mem_Ioi]
  by_cases hx : x ∈ uIcc a b
  · simp [show f x = 0 from hb hx]
  split_ifs with h₁ h₂ h₂ <;> first
    | rfl
    | exact (hx (mem_uIcc.mpr (.inr ⟨h₁.le, not_lt.mp h₂⟩))).elim
    | exact (hx (mem_uIcc.mpr (.inl ⟨h₂.le, not_lt.mp h₁⟩))).elim

/-- Substitution `y = exp x` in integrals over `Ioi a` -/
theorem integral_comp_exp_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a : ℝ) :
    ∫ x in Ioi a, Real.exp x • g (Real.exp x) = ∫ y in Ioi (exp a), g y := by
  have himg : Real.exp '' Ioi a = Ioi (Real.exp a) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Real.exp_lt_exp.mpr hx
    · intro hy
      have hy' : 0 < y := (Real.exp_pos a).trans hy
      refine ⟨Real.log y, ?_, Real.exp_log hy'⟩
      exact Real.exp_lt_exp.mp (by simpa [Real.exp_log hy'] using hy)
  symm
  rw [← himg]
  simpa [abs_of_pos (exp_pos _)] using integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioi (a := a)) (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ exp_injective hxy) g

/-- If `f` takes nonnegative real values and satisfies the Chebyshev-type bound
`∑ k ∈ range n, f k ≤ C * n` for all `n`, then the L-series `LSeries f` converges at `s : ℂ`
for all `s` such that `1 < s.re`. -/
theorem LSeriesSummable_of_sum_range_le_and_nonneg {s : ℂ} {f : ℕ → ℝ} {C : ℝ}
    (hO : ∀ n, ∑ k ∈ range n, f k ≤ C * n) (hf : ∀ n, 0 ≤ f n) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ f n) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hf zero_le_one hs
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ hf k), Real.rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ range (2 * n), f k := sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hf k
    _ ≤ _ := (hO (2 * n)).trans_eq (by grind)


#print axioms HasCompactSupport.comp_exp
#print axioms eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero
#print axioms integral_comp_exp_Ioi
#print axioms LSeriesSummable_of_sum_range_le_and_nonneg
