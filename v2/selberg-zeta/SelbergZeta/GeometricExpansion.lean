import SelbergZeta.LogDerivative

/-! Absolutely convergent expansion of the logarithmic derivative into powers.
The power index is `m + 1`, so no zero-th power occurs. -/

noncomputable section

open Complex

namespace SelbergZeta

variable {P : Type*}

def powerTerm (length : P → ℝ) (s : ℂ) (i : P × ℕ) (m : ℕ) : ℂ :=
  (length i.1 : ℂ) * term length s i ^ (m + 1)

theorem hasSum_powerTerm (length : P → ℝ) (hl : ∀ p, 0 < length p)
    {s : ℂ} (hs : 0 < s.re) (i : P × ℕ) :
    HasSum (powerTerm length s i) (logDerivativeTerm length s i) := by
  change HasSum (fun m ↦ (length i.1 : ℂ) * term length s i ^ (m + 1))
    (logDerivativeTerm length s i)
  have h := (hasSum_geometric_of_norm_lt_one (term_norm_lt_one length hl hs i)).mul_left
    ((length i.1 : ℂ) * term length s i)
  simpa only [logDerivativeTerm, factor, div_eq_mul_inv, pow_succ', mul_assoc] using h

theorem norm_powerTerm (length : P → ℝ) (hl : ∀ p, 0 ≤ length p)
    (s : ℂ) (i : P × ℕ) (m : ℕ) :
    ‖powerTerm length s i m‖ = length i.1 * ‖term length s i‖ ^ (m + 1) := by
  simp only [powerTerm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hl i.1)]

theorem hasSum_norm_powerTerm (length : P → ℝ) (hl : ∀ p, 0 < length p)
    {s : ℂ} (hs : 0 < s.re) (i : P × ℕ) :
    HasSum (fun m ↦ ‖powerTerm length s i m‖)
      ((length i.1 * ‖term length s i‖) / (1 - ‖term length s i‖)) := by
  have h := (hasSum_geometric_of_lt_one (norm_nonneg (term length s i))
    (term_norm_lt_one length hl hs i)).mul_left (length i.1 * ‖term length s i‖)
  simpa only [norm_powerTerm length (fun p ↦ (hl p).le), pow_succ', mul_assoc,
    div_eq_mul_inv, one_mul] using h

theorem summable_norm_powerFamily (length : P → ℝ) {a τ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hτ : Summable fun p ↦ Real.exp (-τ * length p))
    {s : ℂ} (hsτ : τ < s.re) (hs : 0 < s.re) :
    Summable fun j : (P × ℕ) × ℕ ↦ ‖powerTerm length s j.1 j.2‖ := by
  have hpos : ∀ p, 0 < length p := fun p ↦ ha.trans_le (hl p)
  apply (summable_prod_of_nonneg (fun j ↦ norm_nonneg _)).mpr
  refine ⟨fun i ↦ (hasSum_norm_powerTerm length hpos hs i).summable, ?_⟩
  have hw := summable_length_mul_exp length (fun p ↦ (hpos p).le) hsτ hτ
  have hm := summable_length_mul_norm_term length ha hl hw (s := s) le_rfl
  have hd : 0 < 1 - Real.exp (-s.re * a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hs ha]))
  apply (hm.div_const (1 - Real.exp (-s.re * a))).of_nonneg_of_le
    (fun i ↦ tsum_nonneg (fun m ↦ norm_nonneg _))
  intro i
  rw [(hasSum_norm_powerTerm length hpos hs i).tsum_eq]
  exact div_le_div_of_nonneg_left (mul_nonneg (hpos i.1).le (norm_nonneg _)) hd
    (sub_le_sub_left (norm_term_le_systole length ha hl hs.le i) 1)

/-- A flattened, absolutely convergent series of powers equals the logarithmic derivative. -/
theorem logDeriv_eulerProduct_powerFamily (length : P → ℝ) {a τ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hτ : Summable fun p ↦ Real.exp (-τ * length p))
    {s : ℂ} (hsτ : τ < s.re) (hs : 0 < s.re) :
    logDeriv (eulerProduct length) s =
      ∑' j : (P × ℕ) × ℕ, powerTerm length s j.1 j.2 := by
  rw [(summable_norm_powerFamily length ha hl hτ hsτ hs).of_norm.tsum_prod,
    logDeriv_eulerProduct length ha hl hτ hsτ hs]
  apply tsum_congr
  intro i
  exact (hasSum_powerTerm length (fun p ↦ ha.trans_le (hl p)) hs i).tsum_eq.symm

def primitivePowerTerm (length : P → ℝ) (s : ℂ) (p : P) (m : ℕ) : ℂ :=
  (length p : ℂ) * Complex.exp (-(s * (m + 1) * (length p : ℂ))) /
    (1 - Complex.exp (-((m + 1 : ℕ) : ℂ) * (length p : ℂ)))

theorem powerTerm_split (length : P → ℝ) (s : ℂ) (p : P) (k m : ℕ) :
    powerTerm length s (p, k) m =
      ((length p : ℂ) * Complex.exp (-(s * (m + 1) * (length p : ℂ)))) *
        Complex.exp (-((m + 1 : ℕ) : ℂ) * (length p : ℂ)) ^ k := by
  unfold powerTerm term
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem hasSum_powerTerm_shifts (length : P → ℝ) (hl : ∀ p, 0 < length p)
    (s : ℂ) (p : P) (m : ℕ) :
    HasSum (fun k ↦ powerTerm length s (p, k) m) (primitivePowerTerm length s p m) := by
  have hr : ‖Complex.exp (-((m + 1 : ℕ) : ℂ) * (length p : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.neg_im, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m))) (hl p)
  have h := (hasSum_geometric_of_norm_lt_one hr).mul_left
    ((length p : ℂ) * Complex.exp (-(s * (m + 1) * (length p : ℂ))))
  simpa only [powerTerm_split, primitivePowerTerm, div_eq_mul_inv] using h

theorem summable_norm_primitivePowerTerms (length : P → ℝ) {a τ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hτ : Summable fun p ↦ Real.exp (-τ * length p))
    {s : ℂ} (hsτ : τ < s.re) (hs : 0 < s.re) :
    Summable fun i : P × ℕ ↦ ‖primitivePowerTerm length s i.1 i.2‖ := by
  have hperm : Summable (fun j : (P × ℕ) × ℕ ↦
      ‖powerTerm length s (j.1.1, j.2) j.1.2‖) := by
    apply (summable_norm_powerFamily length ha hl hτ hsτ hs).comp_injective
      (i := fun j : (P × ℕ) × ℕ ↦ ((j.1.1, j.2), j.1.2))
    rintro ⟨⟨p, m⟩, k⟩ ⟨⟨q, n⟩, l⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  apply hperm.prod.of_nonneg_of_le (fun i ↦ norm_nonneg _)
  intro i
  rw [← (hasSum_powerTerm_shifts length (fun p ↦ ha.trans_le (hl p)) s i.1 i.2).tsum_eq]
  exact norm_tsum_le_tsum_norm (hperm.prod_factor i)

set_option maxHeartbeats 800000 in
/-- The primitive-power series used to match the hyperbolic term of the trace formula. -/
theorem logDeriv_eulerProduct_primitivePowers (length : P → ℝ) {a τ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hτ : Summable fun p ↦ Real.exp (-τ * length p))
    {s : ℂ} (hsτ : τ < s.re) (hs : 0 < s.re) :
    logDeriv (eulerProduct length) s = ∑' p, ∑' m, primitivePowerTerm length s p m := by
  have hsum := (summable_norm_logDerivativeTerm length ha hl hτ hsτ hs).of_norm
  rw [logDeriv_eulerProduct length ha hl hτ hsτ hs, hsum.tsum_prod]
  apply tsum_congr
  intro p
  have hpower : Summable (fun j : ℕ × ℕ ↦ powerTerm length s (p, j.1) j.2) := by
    apply (summable_norm_powerFamily length ha hl hτ hsτ hs).of_norm.comp_injective
      (i := fun j : ℕ × ℕ ↦ ((p, j.1), j.2))
    intro j k hjk
    exact Prod.ext (congrArg (fun v : (P × ℕ) × ℕ ↦ v.1.2) hjk)
      (congrArg (fun v : (P × ℕ) × ℕ ↦ v.2) hjk)
  calc
    (∑' k, logDerivativeTerm length s (p, k)) =
        ∑' k, ∑' m, powerTerm length s (p, k) m := by
      apply tsum_congr
      intro k
      exact (hasSum_powerTerm length (fun p ↦ ha.trans_le (hl p)) hs (p, k)).tsum_eq.symm
    _ = ∑' m, ∑' k, powerTerm length s (p, k) m := hpower.tsum_comm.symm
    _ = ∑' m, primitivePowerTerm length s p m := by
      apply tsum_congr
      intro m
      exact (hasSum_powerTerm_shifts length (fun p ↦ ha.trans_le (hl p)) s p m).tsum_eq

end SelbergZeta
