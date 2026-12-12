import GaussianPrimePowerTail

noncomputable section
namespace CompactDualSpectrum.FloorIteration

/-- The contribution of the ideal powers of the Gaussian prime `1+i`. -/
def ramifiedWindow (W : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' j : ℕ, (Real.log 2 : ℂ) * W ((2:ℝ)^(j+1)/x)

/-- Each of these powers has Gaussian von Mangoldt coefficient `log 2`. -/
theorem gaussianMangoldt_ramified_pow (j : ℕ) :
    gaussianMangoldt (2^(j+1)) = Real.log 2 := by
  rw [gaussianMangoldt_prime_pow Nat.prime_two (Nat.succ_ne_zero _)]
  simp

theorem ramifiedWindow_eq_gaussian_powers (W : ℝ → ℂ) (x : ℝ) :
    ramifiedWindow W x =
      ∑' j : ℕ, (gaussianMangoldt (2^(j+1)) : ℂ) * W ((2:ℝ)^(j+1)/x) := by
  simp_rw [gaussianMangoldt_ramified_pow]
  rfl

private theorem ramifiedWindow_summable {W : ℝ → ℂ} {a b x : ℝ}
    (hsupp : Function.support W ⊆ Set.Icc a b) (hx : 0 < x) :
    Summable (fun j : ℕ ↦ (Real.log 2 : ℂ) * W ((2:ℝ)^(j+1)/x)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (b*x) (by norm_num : 1 < (2:ℝ))
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro j hj
  have hle : N ≤ j := Nat.le_of_not_gt (Finset.mem_range.not.mp hj)
  have hbig : b < (2:ℝ)^(j+1)/x := by
    apply (lt_div_iff₀ hx).mpr
    exact hN.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hz : W ((2:ℝ)^(j+1)/x) = 0 := by_contra fun hn ↦ hbig.not_ge (hsupp hn).2
  rw [hz, mul_zero]

/-- Shifting the powers of the ramified Gaussian prime leaves one endpoint term. -/
theorem ramifiedWindow_double {W : ℝ → ℂ} {a b x : ℝ}
    (hsupp : Function.support W ⊆ Set.Icc a b) (hx : 0 < x) :
    ramifiedWindow W (2*x) = ramifiedWindow W x + (Real.log 2 : ℂ)*W (1/x) := by
  obtain hsum := ramifiedWindow_summable hsupp (mul_pos (by norm_num : (0:ℝ) < 2) hx)
  rw [ramifiedWindow, hsum.tsum_eq_zero_add, ramifiedWindow, add_comm]
  congr 1
  · apply tsum_congr
    intro j
    have harg : (2:ℝ)^(j+1+1)/(2*x) = (2:ℝ)^(j+1)/x := by
      rw [pow_succ (2:ℝ) (j+1)]
      field_simp
    rw [harg]
  · have harg : (2:ℝ)^(0+1)/(2*x) = 1/x := by norm_num; field_simp
    rw [harg]

/-- Beyond the lower support endpoint, every dyadic iterate has the same
ramified contribution. -/
theorem ramifiedWindow_pow_two_mul {W : ℝ → ℂ} {x : ℝ}
    (hsupp : Function.support W ⊆ Set.Icc (1/2) 2) (hx : 2 < x) (k : ℕ) :
    ramifiedWindow W ((2:ℝ)^k*x) = ramifiedWindow W x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx0 : 0 < x := by linarith
    have hy : x ≤ (2:ℝ)^k*x := le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num))
    have hsmall : 1/((2:ℝ)^k*x) < 1/2 := by
      apply (div_lt_div_iff₀ (hx0.trans_le hy) (by norm_num : 0 < (2:ℝ))).mpr
      linarith
    have hz : W (1/((2:ℝ)^k*x)) = 0 := by_contra fun hn ↦ hsmall.not_ge (hsupp hn).1
    rw [pow_succ', mul_assoc, ramifiedWindow_double hsupp (hx0.trans_le hy), hz, mul_zero, add_zero, ih]

/-- At each positive scale the support ratio four leaves at most three
consecutive powers of the ramified prime in the closed window. -/
theorem ramifiedWindow_norm_le_three {W : ℝ → ℂ} {B x : ℝ}
    (hsupp : Function.support W ⊆ Set.Icc (1/2) 2) (hW : ∀ t, ‖W t‖ ≤ B)
    (hx : 0 < x) : ‖ramifiedWindow W x‖ ≤ 3*B*Real.log 2 := by
  classical
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (x/2) (by norm_num : 1 < (2:ℝ))
  have hex : ∃ j : ℕ, x/2 ≤ (2:ℝ)^(j+1) :=
    ⟨m, hm.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))⟩
  let N := Nat.find hex
  have hfirst : x/2 ≤ (2:ℝ)^(N+1) := Nat.find_spec hex
  let s := Finset.Ico N (N+3)
  have hzero (j : ℕ) (hj : j ∉ s) :
      (Real.log 2 : ℂ) * W ((2:ℝ)^(j+1)/x) = 0 := by
    have hz : W ((2:ℝ)^(j+1)/x) = 0 := by
      by_contra h
      have hb := hsupp h
      apply hj
      apply Finset.mem_Ico.mpr
      constructor
      · apply le_of_not_gt
        intro hlt
        apply Nat.find_min hex hlt
        have := (le_div_iff₀ hx).mp hb.1
        linarith
      · by_contra! hlate
        have hl : 8*(2:ℝ)^(N+1) ≤ (2:ℝ)^(j+1) := calc
          _ = (2:ℝ)^((N+1)+3) := by rw [pow_add]; ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
        have := (div_le_iff₀ hx).mp hb.2
        linarith
    rw [hz, mul_zero]
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [ramifiedWindow, tsum_eq_sum hzero]
  calc
    _ ≤ ∑ j ∈ s, ‖(Real.log 2 : ℂ) * W ((2:ℝ)^(j+1)/x)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ s, Real.log 2 * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
      exact mul_le_mul_of_nonneg_left (hW _) hlog
    _ = _ := by simp [s]; ring

/-- The signed dyadic difference for the ramified prime has a constant
bound at every positive scale. -/
theorem ramifiedDifference_norm_le_four {W : ℝ → ℂ} {B x : ℝ}
    (hsupp : Function.support W ⊆ Set.Icc (1/2) 2) (hW : ∀ t, ‖W t‖ ≤ B)
    (hx : 0 < x) :
    ‖2 * ramifiedWindow W x - ramifiedWindow W (2*x)‖ ≤ 4*B*Real.log 2 := by
  rw [ramifiedWindow_double hsupp hx, show 2 * ramifiedWindow W x -
    (ramifiedWindow W x + (Real.log 2 : ℂ)*W (1/x)) =
      ramifiedWindow W x - (Real.log 2 : ℂ)*W (1/x) by ring]
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  calc
    _ ≤ 3*B*Real.log 2 + Real.log 2*B :=
      add_le_add (ramifiedWindow_norm_le_three hsupp hW hx) (mul_le_mul_of_nonneg_left (hW _) hlog)
    _ = _ := by ring

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.gaussianMangoldt_ramified_pow
#print axioms CompactDualSpectrum.FloorIteration.ramifiedWindow_eq_gaussian_powers
#print axioms CompactDualSpectrum.FloorIteration.ramifiedWindow_double
#print axioms CompactDualSpectrum.FloorIteration.ramifiedWindow_pow_two_mul
#print axioms CompactDualSpectrum.FloorIteration.ramifiedWindow_norm_le_three
#print axioms CompactDualSpectrum.FloorIteration.ramifiedDifference_norm_le_four
