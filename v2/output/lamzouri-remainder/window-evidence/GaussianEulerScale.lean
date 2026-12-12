import PrimeWindowMellin
import GaussianEulerRecursion

noncomputable section
open ArithmeticFunction Set

namespace CompactDualSpectrum

/-- Restricting the integer coefficients to multiples of a positive norm
rescales the parameter of the actual weighted sum. -/
theorem normWindowSum_multiples {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ)
    (W : ℝ → ℂ) (x : ℝ) :
    normWindowSum (fun n ↦ if q ∣ n then f (n/q) else 0) W x =
      normWindowSum f W (x/q) := by
  let g := fun n : ℕ ↦ (if q ∣ n then f (n/q) else 0) * W (n/x)
  have hi : Function.Injective (fun m : ℕ ↦ m*q) :=
    fun _ _ he ↦ Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq) he
  have hs : Function.support g ⊆ range (fun m : ℕ ↦ m*q) := by
    intro n hn
    by_cases hd : q ∣ n
    · exact ⟨n/q, Nat.div_mul_cancel hd⟩
    · exact False.elim (hn (by simp [g, hd]))
  change (∑' n, g n) = _
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro m
  simp only [g, dvd_mul_left, if_true, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hq),
    Nat.cast_mul, div_div_eq_mul_div]

private theorem normWindowSum_smul (a : ℂ) (f : ℕ → ℂ) (W : ℝ → ℂ) (x : ℝ) :
    normWindowSum (fun n ↦ a*f n) W x = a * normWindowSum f W x := by
  simp only [normWindowSum, mul_assoc, tsum_mul_left]

/-- A single local Euler monomial acts on a real scale by a single dilation. -/
theorem normWindowSum_gaussianNormAtom {q : ℕ} (hq : q ≠ 0) (a : ℝ)
    (f : ArithmeticFunction ℝ) (W : ℝ → ℂ) (x : ℝ) :
    normWindowSum (fun n ↦ ((gaussianNormAtom q a * f) n : ℂ)) W x =
      (a : ℂ) * normWindowSum (fun n ↦ (f n : ℂ)) W (x/q) := by
  rw [← normWindowSum_smul, ← normWindowSum_multiples hq]
  congr 1
  funext n
  rw [gaussianNormAtom_mul_apply hq]
  split <;> simp

private theorem normWindowSum_sub_add {a b x : ℝ} (hx : 0 < x)
    {W : ℝ → ℂ} (hW : Function.support W ⊆ Icc a b) (f g k : ArithmeticFunction ℝ) :
    normWindowSum (fun n ↦ ((f-g+k) n : ℂ)) W x =
      normWindowSum (fun n ↦ (f n : ℂ)) W x -
      normWindowSum (fun n ↦ (g n : ℂ)) W x + normWindowSum (fun n ↦ (k n : ℂ)) W x := by
  have hf := normWindowSummable hx (fun n ↦ (f n : ℂ)) hW
  have hg := normWindowSummable hx (fun n ↦ (g n : ℂ)) hW
  have hk := normWindowSummable hx (fun n ↦ (k n : ℂ)) hW
  unfold normWindowSum
  rw [← hf.tsum_sub hg, ← (hf.sub hg).tsum_add hk]
  apply tsum_congr
  intro n
  change ((f n - g n + k n : ℝ) : ℂ) * W (n/x) = _
  push_cast
  ring

/-- The arithmetic window after including the local inverse factors at S. -/
def gaussianEulerWindow (S : Finset ℕ) (f : ArithmeticFunction ℝ) (W : ℝ → ℂ)
    (x : ℝ) : ℂ :=
  normWindowSum (fun n ↦ ((gaussianEulerPrefix S * f) n : ℂ)) W x

/-- Inserting one local Euler factor acts on three evaluations of the same
window at positive real scales. Taking f to be gaussianParityLog gives the
finite Euler recursion for the signed Gaussian lattice profile. -/
theorem gaussianEulerWindow_insert {p : ℕ} {S : Finset ℕ} (hp : p ≠ 0) (hmem : p ∉ S)
    (f : ArithmeticFunction ℝ) {W : ℝ → ℂ} {a b x : ℝ}
    (hW : Function.support W ⊆ Icc a b) (hx : 0 < x) :
    gaussianEulerWindow (insert p S) f W x =
      gaussianEulerWindow S f W x - (1 + (gaussianCharCoeff p : ℂ)) *
        gaussianEulerWindow S f W (x/p) + (gaussianCharCoeff p : ℂ) *
        gaussianEulerWindow S f W (x/(p : ℝ)^2) := by
  unfold gaussianEulerWindow
  rw [gaussianEulerPrefix_insert_convolve hp hmem, normWindowSum_sub_add hx hW,
    normWindowSum_gaussianNormAtom hp, normWindowSum_gaussianNormAtom (mul_ne_zero hp hp)]
  simp [pow_two]

/-- Even a smooth input on positive scales with the exact square-root envelope
can amplify at the first split prime. The arithmetic input needs more information
about the signs at three related scales. -/
theorem split_five_can_amplify_sqrt_bound :
    ∃ F : ℝ → ℝ, (∀ x : ℝ, |F x| ≤ Real.sqrt x) ∧
      1 < F 1 - 2*F (1/5) + F (1/25) := by
  let F := fun x : ℝ ↦ Real.sqrt x * Real.cos (Real.pi * (Real.log x / Real.log 5))
  refine ⟨F, fun x ↦ ?_, ?_⟩
  · simp only [F, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg x) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  · have hlog : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 5)).ne'
    have h₁ : Real.log (1/5) / Real.log 5 = -1 := by
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]
      field_simp
      ring
    have h₂ : Real.log (1/25) / Real.log 5 = -2 := by
      rw [show (25:ℝ) = 5^2 by norm_num, Real.log_div one_ne_zero (by norm_num), Real.log_one, Real.log_pow]
      field_simp
      ring
    dsimp [F]
    rw [h₁, h₂]
    have hc : Real.cos (Real.pi * (-2)) = 1 := by
      rw [show Real.pi * (-2) = -(2 * Real.pi) by ring, Real.cos_neg, Real.cos_two_pi]
    rw [hc]
    simp only [Real.sqrt_one, Real.log_one, zero_div, mul_zero, Real.cos_zero, mul_one,
      mul_neg_one, Real.cos_neg, Real.cos_pi]
    linarith [Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 1/5),
      Real.sqrt_nonneg (1/25)]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.normWindowSum_multiples
#print axioms CompactDualSpectrum.normWindowSum_gaussianNormAtom
#print axioms CompactDualSpectrum.gaussianEulerWindow_insert
#print axioms CompactDualSpectrum.split_five_can_amplify_sqrt_bound
