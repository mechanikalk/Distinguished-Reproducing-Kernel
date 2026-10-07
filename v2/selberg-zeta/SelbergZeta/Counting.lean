import SelbergZeta.EulerProduct

/-!
Deriving the analytic summability hypothesis from an exponential shell-count bound.
The construction of these shells and the bound for primitive geodesics is still open.
-/

noncomputable section

namespace SelbergZeta

/-- Finite shells of lengths, with at most `C exp(b n)` entries in shell `n`,
give primitive exponential summability to the right of `b` (and of zero).
Only the lower endpoint of each shell is needed. -/
theorem summable_of_shell_bound {Shell : ℕ → Type*} [∀ n, Fintype (Shell n)]
    (length : (Σ n, Shell n) → ℝ) {C b σ : ℝ}
    (hl : ∀ i, (i.1 : ℝ) ≤ length i)
    (hcount : ∀ n, (Fintype.card (Shell n) : ℝ) ≤ C * Real.exp (b * n))
    (hσ : 0 ≤ σ) (hb : b < σ) :
    Summable (fun i ↦ Real.exp (-σ * length i)) := by
  apply (summable_sigma_of_nonneg (fun i ↦ (Real.exp_pos _).le)).mpr
  refine ⟨fun n ↦ (hasSum_fintype (fun j : Shell n ↦ Real.exp (-σ * length ⟨n, j⟩))).summable, ?_⟩
  have hgeo : Summable (fun n : ℕ ↦ C * Real.exp (b - σ) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (sub_neg.mpr hb))).mul_left C
  apply hgeo.of_nonneg_of_le (fun n ↦ tsum_nonneg (fun _ ↦ (Real.exp_pos _).le))
  intro n
  calc
    (∑' j : Shell n, Real.exp (-σ * length ⟨n, j⟩))
        ≤ (Fintype.card (Shell n) : ℝ) * Real.exp (-σ * n) := by
          rw [tsum_fintype]
          calc
            (∑ j : Shell n, Real.exp (-σ * length ⟨n, j⟩))
                ≤ ∑ _j : Shell n, Real.exp (-σ * n) := by
                  apply Finset.sum_le_sum
                  intro j _
                  apply Real.exp_le_exp.mpr
                  exact mul_le_mul_of_nonpos_left (hl ⟨n, j⟩) (neg_nonpos.mpr hσ)
            _ = _ := by simp
    _ ≤ (C * Real.exp (b * n)) * Real.exp (-σ * n) :=
      mul_le_mul_of_nonneg_right (hcount n) (Real.exp_pos _).le
    _ = C * Real.exp (b - σ) ^ n := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      ring

/-- The scalar product is nonzero for actual length data satisfying a shell-count bound.
This does not construct that data from a quotient of the hyperbolic plane. -/
theorem eulerProduct_ne_zero_of_shell_bound
    {Shell : ℕ → Type*} [∀ n, Fintype (Shell n)]
    (length : (Σ n, Shell n) → ℝ) {C b a : ℝ}
    (ha : 0 < a) (hmin : ∀ i, a ≤ length i)
    (hl : ∀ i, (i.1 : ℝ) ≤ length i)
    (hcount : ∀ n, (Fintype.card (Shell n) : ℝ) ≤ C * Real.exp (b * n))
    {s : ℂ} (hs : 0 < s.re) (hb : b < s.re) : eulerProduct length s ≠ 0 :=
  eulerProduct_ne_zero length ha hmin
    (summable_of_shell_bound length hl hcount hs.le hb) le_rfl hs

/-- Holomorphy on the entire open half-plane to the right of a nonnegative growth exponent. -/
theorem differentiableOn_eulerProduct_of_shell_bound
    {Shell : ℕ → Type*} [∀ n, Fintype (Shell n)]
    (length : (Σ n, Shell n) → ℝ) {C b a : ℝ}
    (ha : 0 < a) (hmin : ∀ i, a ≤ length i) (hb : 0 ≤ b)
    (hl : ∀ i, (i.1 : ℝ) ≤ length i)
    (hcount : ∀ n, (Fintype.card (Shell n) : ℝ) ≤ C * Real.exp (b * n)) :
    DifferentiableOn ℂ (eulerProduct length) {s : ℂ | b < s.re} :=
  differentiableOn_eulerProduct_of_summable_above length ha hmin
    (fun σ hσ ↦ summable_of_shell_bound length (σ := σ) hl hcount (hb.trans hσ.le) hσ)

end SelbergZeta
