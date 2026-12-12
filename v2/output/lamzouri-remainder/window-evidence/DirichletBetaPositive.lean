import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

open MeasureTheory Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace CompactDualSpectrum

private abbrev betaChar : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
private def betaPartial (n : ℕ) : ℝ := if n%4 = 1 ∨ n%4 = 2 then 1 else 0

private theorem betaPartial_step (n : ℕ) :
    (betaPartial (n+1) : ℂ) = (betaPartial n : ℂ) + betaChar (n+1 : ℕ) := by
  change _ = _ + (Int.castRingHom ℂ) (ZMod.χ₄ ((n+1 : ℕ) : ZMod 4))
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  unfold betaPartial
  split_ifs <;> norm_num at * <;> omega

private theorem betaPartial_sum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, betaChar k = (betaPartial n : ℂ) := by
  induction n with
  | zero => simp [betaPartial]
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, betaPartial_step]

private theorem betaChar_ne : betaChar ≠ 1 := by
  intro he
  have heq := DFunLike.congr_fun he (3 : ZMod 4)
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at heq
  change ((ZMod.χ₄ 3 : ℤ) : ℂ) = 1 at heq
  norm_num [ZMod.χ₄] at heq

private def betaTail (t : ℝ) : ℂ := if 1 < t then (betaPartial ⌊t⌋₊ : ℂ) else 0

private lemma betaTail_meas : Measurable betaTail := by
  unfold betaTail
  exact Measurable.ite measurableSet_Ioi ((measurable_of_countable (fun n : ℕ ↦ (betaPartial n : ℂ))).comp Nat.measurable_floor) measurable_const

private lemma betaPartial_norm (n : ℕ) : ‖(betaPartial n : ℂ)‖ ≤ 1 := by
  unfold betaPartial
  split_ifs <;> simp

private lemma betaTail_norm (t : ℝ) : ‖betaTail t‖ ≤ 1 := by
  unfold betaTail
  split_ifs
  · exact betaPartial_norm _
  · simp

private lemma betaTail_local : LocallyIntegrableOn betaTail (Ioi 0) := by
  refine (locallyIntegrable_iff.mpr fun k hk ↦ ?_).locallyIntegrableOn _
  exact Measure.integrableOn_of_bounded hk.measure_lt_top.ne betaTail_meas.aestronglyMeasurable
    (Eventually.of_forall betaTail_norm)

private lemma betaTail_atTop : betaTail =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
  simpa using betaTail_norm t

private lemma betaTail_atZero (b : ℝ) : betaTail =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  simp [betaTail, not_lt.mpr ht.2.le]

private lemma beta_mellin (s : ℂ) :
    mellin betaTail (-s) =
      ∫ t in Ioi (1 : ℝ), (betaPartial ⌊t⌋₊ : ℂ) * (t : ℂ)^(-(s+1)) := by
  unfold mellin
  have h (t : ℝ) : (t : ℂ)^(-s-1) • betaTail t =
      (Ioi (1 : ℝ)).indicator (fun u : ℝ ↦ (betaPartial ⌊u⌋₊ : ℂ) * (u : ℂ)^(-(s+1))) t := by
    simp only [betaTail, indicator, mem_Ioi, smul_eq_mul]
    rw [show -(s+1) = -s-1 by ring]
    split_ifs <;> ring
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi,
    sup_of_le_left zero_le_one]

/-- The beta integral is obtained from the actual L-function on its half-plane
of absolute convergence, and continued through Re(s)>0. -/
private lemma beta_eq (s : ℂ) (hs : 0 < s.re) :
    betaChar.LFunction s = s * mellin betaTail (-s) := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hM : AnalyticOnNhd ℂ (fun z : ℂ ↦ z * mellin betaTail (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz' : (-z).re < 0 := by change 0 < z.re at hz; simpa using hz
    have h := mellin_differentiableAt_of_isBigO_rpow betaTail_local betaTail_atTop hz'
      (betaTail_atZero ((-z).re-1)) (by linarith)
    exact (differentiableAt_id.mul (h.comp z differentiable_neg.differentiableAt)).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ betaChar.LFunction U := fun w _ ↦ (betaChar.differentiable_LFunction betaChar_ne).analyticAt w
  apply hL.eqOn_of_preconnected_of_eventuallyEq hM (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by simp [U]) _ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {z | 1 < z.re} by simp)] with z hz
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖betaChar k‖) =O[atTop] fun n ↦ (n : ℝ)^ (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    simp only [one_mul, Real.rpow_one, Real.norm_natCast]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ betaChar.norm_le_one k
      _ = _ := by simp [Nat.card_Icc]
  rw [betaChar.LFunction_eq_LSeries hz, LSeries_eq_mul_integral' (fun n : ℕ ↦ betaChar n) zero_le_one hz hO]
  simp only [betaPartial_sum, beta_mellin]

/-- On the entire positive real axis, the actual Dirichlet beta function has
strictly positive real part. The partial-sum density is nonnegative and is
identically one on the interval (1,2). -/
theorem dirichletBeta_re_pos {x : ℝ} (hx : 0 < x) :
    0 < (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (x : ℂ)).re := by
  let G := fun t : ℝ ↦ betaPartial ⌊t⌋₊ * t^(-(x+1))
  have hGm : Measurable G :=
    ((measurable_of_countable betaPartial).comp Nat.measurable_floor).mul (measurable_id.pow_const _)
  have hGint : IntegrableOn G (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(x+1)) (by linarith) one_pos).mono' hGm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply Eventually.of_forall
    intro t ht
    dsimp [G, betaPartial]
    split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ t by exact le_of_lt (one_pos.trans ht)) _)]
    exact Real.rpow_nonneg (le_of_lt (one_pos.trans ht)) _
  have hn : ∀ t, t ∈ Ioi (1 : ℝ) → 0 ≤ G t := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (one_pos.trans ht)
    dsimp [G, betaPartial]
    split_ifs <;> positivity
  have hi : 0 < ∫ t in Ioi (1 : ℝ), G t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hn)) hGint).mpr
    have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support G ∩ Ioi 1 := by
      intro t ht
      have ht0 : 0 < t := one_pos.trans ht.1
      have hf : ⌊t⌋₊ = 1 := (Nat.floor_eq_iff ht0.le).mpr ⟨by simpa using ht.1.le, by norm_num; exact ht.2⟩
      refine ⟨?_, ht.1⟩
      change betaPartial ⌊t⌋₊ * t^(-(x+1)) ≠ 0
      rw [hf]
      simpa [betaPartial] using (Real.rpow_pos_of_pos ht0 (-(x+1))).ne'
    exact lt_of_lt_of_le ((Measure.measure_Ioo_pos volume).mpr (by norm_num : (1 : ℝ) < 2)) (measure_mono hsub)
  change 0 < (betaChar.LFunction (x : ℂ)).re
  rw [beta_eq (x : ℂ) hx, beta_mellin]
  have he : (∫ t in Ioi (1 : ℝ), (betaPartial ⌊t⌋₊ : ℂ) * (t : ℂ)^(-((x : ℂ)+1))) =
      ((∫ t in Ioi (1 : ℝ), G t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change _ = ((betaPartial ⌊t⌋₊ * t^(-(x+1)) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt (one_pos.trans ht))]
    push_cast
    rfl
  rw [he, ←Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hx hi

theorem dirichletBeta_ne_zero_of_pos {x : ℝ} (hx : 0 < x) :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (x : ℂ) ≠ 0 := by
  intro hz
  have h := dirichletBeta_re_pos hx
  rw [hz, Complex.zero_re] at h
  exact lt_irrefl _ h

end CompactDualSpectrum
#print axioms CompactDualSpectrum.dirichletBeta_re_pos

#print axioms CompactDualSpectrum.dirichletBeta_ne_zero_of_pos
