import SelbergZeta.ModularEisenstein
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Holomorphy in the spectral parameter on the convergence half-plane, proved
by uniform summable bounds on vertical strips. -/

noncomputable section

open Complex UpperHalfPlane Set

namespace SelbergZeta

theorem norm_positive_cpow_le_endpoints {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    {s : ℂ} (has : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖(t : ℂ) ^ s‖ ≤ ‖(t : ℂ) ^ (a : ℂ)‖ + ‖(t : ℂ) ^ (b : ℂ)‖ := by
  have hs0 : s.re ≠ 0 := ne_of_gt (ha.trans_le has)
  have hb : 0 < b := (ha.trans_le has).trans_le hsb
  rw [norm_cpow_eq_rpow_re_of_nonneg ht hs0,
    norm_cpow_eq_rpow_re_of_nonneg ht (by simpa using ha.ne'),
    norm_cpow_eq_rpow_re_of_nonneg ht (by simpa using hb.ne')]
  simp only [ofReal_re]
  by_cases ht1 : 1 ≤ t
  · exact (Real.rpow_le_rpow_of_exponent_le ht1 hsb).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ht _))
  · exact (Real.rpow_le_rpow_of_exponent_ge' ht (le_of_not_ge ht1) ha.le has).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ht _))

theorem differentiableOn_modularEisenstein_strip (z : ℍ) {a b : ℝ}
    (ha : 1 < a) (hab : a < b) :
    DifferentiableOn ℂ (fun s ↦ modularEisenstein s z)
      {s : ℂ | a < s.re ∧ s.re < b} := by
  have hua := modularEisenstein_absolutely_convergent (s := (a : ℂ)) (by simpa using ha) z
  have hub := modularEisenstein_absolutely_convergent (s := (b : ℂ))
    (by simpa using ha.trans hab) z
  have hU : IsOpen {s : ℂ | a < s.re ∧ s.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hd := differentiableOn_tsum_of_summable_norm (hua.add hub)
    (F := fun v : PrimitiveModularRow ↦ fun s : ℂ ↦ modularEisensteinSummand s v.1 z)
    (fun _ ↦ differentiableOn_id.const_cpow (Or.inr (by
      intro s hs hzero
      change s = 0 at hzero
      have hsre : 1 < s.re := ha.trans hs.1
      simp only [hzero, zero_re] at hsre
      linarith))) hU
    (fun v _ hs ↦ norm_positive_cpow_le_endpoints
      (div_nonneg z.im_pos.le (sq_nonneg _)) (by linarith) hs.1.le hs.2.le)
  exact hd.const_mul (1 / 2 : ℂ)

theorem differentiableAt_modularEisenstein {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    DifferentiableAt ℂ (fun w ↦ modularEisenstein w z) s := by
  have ha : 1 < (1 + s.re) / 2 := by linarith
  have hab : (1 + s.re) / 2 < s.re + 1 := by linarith
  apply (differentiableOn_modularEisenstein_strip z ha hab).differentiableAt
  apply ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
  change (1 + s.re) / 2 < s.re ∧ s.re < s.re + 1
  constructor <;> linarith

end SelbergZeta
