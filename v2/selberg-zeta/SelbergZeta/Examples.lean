import SelbergZeta.Counting

/-! Non-vacuity and boundary checks for the analytic layer. These length data are
not asserted to come from a hyperbolic surface. -/

noncomputable section

namespace SelbergZeta.Examples

def integerLengths (n : ℕ) : ℝ := n + 1

theorem integerLengths_summable {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n ↦ Real.exp (-σ * integerLengths n)) := by
  have hgeo : Summable (fun n : ℕ ↦ Real.exp (-σ) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hσ))
  apply (hgeo.mul_left (Real.exp (-σ))).congr
  intro n
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  unfold integerLengths
  ring

/-- An infinite, explicitly specified length family satisfies the product theorem. -/
theorem integerLengths_product_ne_zero {s : ℂ} (hs : 0 < s.re) :
    eulerProduct integerLengths s ≠ 0 := by
  exact eulerProduct_ne_zero integerLengths (a := 1) zero_lt_one
    (fun n ↦ by unfold integerLengths; exact le_add_of_nonneg_left (Nat.cast_nonneg n))
    (integerLengths_summable hs) le_rfl hs

/-- The strict right-half-plane hypothesis cannot be discarded: factors vanish at zero. -/
theorem factor_zero_at_boundary (length : ℕ → ℝ) (p : ℕ) :
    factor length 0 (p, 0) = 0 := by
  simp [factor, term]

end SelbergZeta.Examples
