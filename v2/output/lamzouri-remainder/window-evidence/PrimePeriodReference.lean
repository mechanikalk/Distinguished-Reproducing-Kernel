import PrimePeriodBudget

/-!
# Comparison with the rounding in Lenstra–Pomerance Algorithm 3.3

Step 3 chooses D strictly above both real cutoffs, then constructs
a degree d at least D. Step 4 allows more than one rounding for b.
Only the upper inequality on the real shift target is needed here.
See Lenstra and Pomerance, JEMS 21 (2019), 1237, DOI 10.4171/JEMS/861.
-/

namespace CompactDualSpectrum

/-- The degree choice in Step 3 gives the integer degree hypothesis. -/
theorem lp_degree_bound {n D d : ℕ} (hn : 1 < n)
    (hD : Real.log n ^ 2 / (3 * Real.log 2 ^ 2) < D) (hd : D ≤ d) :
    (aksBits n - 1) ^ 2 < 3 * d := by
  have hu : (Real.logb 2 n) ^ 2 / 3 < D := by
    rw [Real.logb, div_pow, div_div, mul_comm (Real.log 2 ^ 2)]
    exact hD
  have hhigh : (Real.logb 2 n) ^ 2 < (3 : ℝ) * d := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)] at hu
    have hle : (D : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact_mod_cast (published_order_ge hn).trans_lt hhigh

/-- Any b allowed by Step 4 is at least the Proposition 2.8 count. -/
theorem lp_floor_le_step_four {n d b : ℕ} (hn : 1 < n)
    (hb : Real.sqrt ((d : ℝ) / 3) * Real.log n / Real.log 2 < (b : ℝ) + 1) :
    lpChecks n d ≤ b := by
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show (1 : ℝ) ≤ n by exact_mod_cast hn.le)
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (mul_nonneg (Real.sqrt_nonneg _) hlog)).mpr
  rw [Real.logb, ← mul_div_assoc, Nat.cast_succ]
  exact hb

/-- At most two thirds of the Step 6 full batch at the same degree,
even with a separate zero-shift check. -/
theorem lp_algorithm_comparison {n D d b : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hD : Real.log n ^ 2 / (3 * Real.log 2 ^ 2) < D) (hd : D ≤ d)
    (hb : Real.sqrt ((d : ℝ) / 3) * Real.log n / Real.log 2 < (b : ℝ) + 1) :
    3 * (periodChecks (aksBits n) d + 1) ≤ 2 * b :=
  (period_checks_with_zero_le_two_thirds h32 (lp_degree_bound hn hD hd)).trans
    (Nat.mul_le_mul_left _ (lp_floor_le_step_four hn hb))

/-- With identical setup and the same positive price per identity,
the full-batch cost strictly decreases for every such choice of b. -/
theorem lp_fixed_cost_saving {n D d b : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hD : Real.log n ^ 2 / (3 * Real.log 2 ^ 2) < D) (hd : D ≤ d)
    (hb : Real.sqrt ((d : ℝ) / 3) * Real.log n / Real.log 2 < (b : ℝ) + 1)
    (setup perCheck : ℕ) (hcost : 0 < perCheck) :
    setup + (periodChecks (aksBits n) d + 1) * perCheck < setup + b * perCheck := by
  have h := lp_algorithm_comparison hn h32 hD hd hb
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hcost) _

end CompactDualSpectrum

#print axioms CompactDualSpectrum.lp_degree_bound
#print axioms CompactDualSpectrum.lp_floor_le_step_four
#print axioms CompactDualSpectrum.lp_algorithm_comparison
#print axioms CompactDualSpectrum.lp_fixed_cost_saving
