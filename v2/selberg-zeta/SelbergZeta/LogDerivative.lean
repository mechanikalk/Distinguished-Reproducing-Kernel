import SelbergZeta.EulerProduct
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn

/-!
The logarithmic derivative of the scalar Euler product in its convergence half-plane.
All differentiations and absolute summability assertions are proved here. This is
an analytic input to the trace-formula argument, not a substitute for that argument.
-/

noncomputable section

open Complex Filter Topology

namespace SelbergZeta

variable {P : Type*}

def logDerivativeTerm (length : P → ℝ) (s : ℂ) (i : P × ℕ) : ℂ :=
  (length i.1 : ℂ) * term length s i / factor length s i

theorem hasDerivAt_factor (length : P → ℝ) (s : ℂ) (i : P × ℕ) :
    HasDerivAt (fun z ↦ factor length z i) ((length i.1 : ℂ) * term length s i) s := by
  have hlin : HasDerivAt (fun z : ℂ ↦ -((z + i.2) * (length i.1 : ℂ)))
      (-(length i.1 : ℂ)) s := by
    simpa using (((hasDerivAt_id s).add_const (i.2 : ℂ)).mul_const (length i.1 : ℂ)).neg
  convert (hasDerivAt_const s (1 : ℂ)).sub hlin.cexp using 1
  simp [term]
  ring

theorem logDeriv_factor (length : P → ℝ) (s : ℂ) (i : P × ℕ) :
    logDeriv (fun z ↦ factor length z i) s = logDerivativeTerm length s i := by
  rw [logDeriv_apply, (hasDerivAt_factor length s i).deriv]
  rfl

/-- Moving strictly to the right absorbs a factor of length in the summability estimate. -/
theorem summable_length_mul_exp (length : P → ℝ) (hl : ∀ p, 0 ≤ length p)
    {τ σ : ℝ} (hτσ : τ < σ) (hτ : Summable fun p ↦ Real.exp (-τ * length p)) :
    Summable fun p ↦ length p * Real.exp (-σ * length p) := by
  apply (hτ.div_const (σ - τ)).of_nonneg_of_le (fun p ↦ mul_nonneg (hl p) (Real.exp_pos _).le)
  intro p
  apply (le_div_iff₀ (sub_pos.mpr hτσ)).mpr
  have he : (σ - τ) * length p ≤ Real.exp ((σ - τ) * length p) := by
    have := Real.add_one_le_exp ((σ - τ) * length p)
    linarith
  calc
    (length p * Real.exp (-σ * length p)) * (σ - τ)
        = ((σ - τ) * length p) * Real.exp (-σ * length p) := by ring
    _ ≤ Real.exp ((σ - τ) * length p) * Real.exp (-σ * length p) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (-τ * length p) := by rw [← Real.exp_add]; congr 1; ring

theorem summable_length_mul_norm_term (length : P → ℝ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ length p * Real.exp (-σ * length p))
    {s : ℂ} (hs : σ ≤ s.re) :
    Summable fun i : P × ℕ ↦ length i.1 * ‖term length s i‖ := by
  have hpos : ∀ p, 0 ≤ length p := fun p ↦ ha.le.trans (hl p)
  have hg : Summable (fun n : ℕ ↦ Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hm := hσ.mul_of_nonneg hg
    (fun p ↦ mul_nonneg (hpos p) (Real.exp_pos _).le) (fun n ↦ by positivity)
  apply hm.of_nonneg_of_le (fun i ↦ mul_nonneg (hpos i.1) (norm_nonneg _))
  intro i
  calc
    length i.1 * ‖term length s i‖ ≤
        length i.1 * (Real.exp (-σ * length i.1) * Real.exp (-a) ^ i.2) :=
      mul_le_mul_of_nonneg_left (norm_term_le length hl hpos hs i) (hpos i.1)
    _ = _ := by ring

theorem norm_term_le_systole (length : P → ℝ) {a : ℝ} (ha : 0 < a)
    (hl : ∀ p, a ≤ length p) {s : ℂ} (hs : 0 ≤ s.re) (i : P × ℕ) :
    ‖term length s i‖ ≤ Real.exp (-s.re * a) := by
  rw [norm_term]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (hl i.1) hs
  have h₂ := mul_nonneg (Nat.cast_nonneg i.2 : (0 : ℝ) ≤ i.2) (ha.le.trans (hl i.1))
  nlinarith

theorem factor_norm_lower_bound (length : P → ℝ) {a : ℝ} (ha : 0 < a)
    (hl : ∀ p, a ≤ length p) {s : ℂ} (hs : 0 ≤ s.re) (i : P × ℕ) :
    1 - Real.exp (-s.re * a) ≤ ‖factor length s i‖ := by
  have h : 1 - ‖term length s i‖ ≤ ‖factor length s i‖ := by
    simpa only [norm_one, factor] using norm_sub_norm_le (1 : ℂ) (term length s i)
  have hb := norm_term_le_systole length ha hl hs i
  exact (sub_le_sub_left hb 1).trans h

theorem norm_logDerivativeTerm_le (length : P → ℝ) {a : ℝ} (ha : 0 < a)
    (hl : ∀ p, a ≤ length p) {s : ℂ} (hs : 0 < s.re) (i : P × ℕ) :
    ‖logDerivativeTerm length s i‖ ≤
      (length i.1 * ‖term length s i‖) / (1 - Real.exp (-s.re * a)) := by
  have hpos : 0 ≤ length i.1 := ha.le.trans (hl i.1)
  have hd : 0 < 1 - Real.exp (-s.re * a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hs ha]))
  rw [logDerivativeTerm, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  exact div_le_div_of_nonneg_left (mul_nonneg hpos (norm_nonneg _)) hd
    (factor_norm_lower_bound length ha hl hs.le i)

theorem summable_norm_logDerivativeTerm (length : P → ℝ) {a τ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hτ : Summable fun p ↦ Real.exp (-τ * length p))
    {s : ℂ} (hsτ : τ < s.re) (hs : 0 < s.re) :
    Summable fun i ↦ ‖logDerivativeTerm length s i‖ := by
  have hw := summable_length_mul_exp length (fun p ↦ ha.le.trans (hl p)) hsτ hτ
  have hm := summable_length_mul_norm_term length ha hl hw (s := s) le_rfl
  exact (hm.div_const (1 - Real.exp (-s.re * a))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_logDerivativeTerm_le length ha hl hs)

/-- Differentiating the actual convergent product, with absolute convergence of the result. -/
theorem logDeriv_eulerProduct (length : P → ℝ) {a τ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hτ : Summable fun p ↦ Real.exp (-τ * length p))
    {s : ℂ} (hsτ : τ < s.re) (hs : 0 < s.re) :
    logDeriv (eulerProduct length) s = ∑' i, logDerivativeTerm length s i := by
  have hsum : Summable fun i ↦ logDeriv (fun z ↦ factor length z i) s := by
    simp_rw [logDeriv_factor]
    exact (summable_norm_logDerivativeTerm length ha hl hτ hsτ hs).of_norm
  have h := logDeriv_tprod_eq_tsum
    (isOpen_lt continuous_const Complex.continuous_re) hsτ
    (factor_ne_zero length (fun p ↦ ha.trans_le (hl p)) hs)
    (fun i z _ ↦ (hasDerivAt_factor length z i).differentiableAt.differentiableWithinAt)
    hsum (hasProdLocallyUniformlyOn_factor length ha hl hτ).multipliableLocallyUniformlyOn
    (eulerProduct_ne_zero length ha hl hτ hsτ.le hs)
  simpa only [eulerProduct, logDeriv_factor] using h

end SelbergZeta
