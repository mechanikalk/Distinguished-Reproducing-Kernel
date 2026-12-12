import CompactPrimeTorus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology ENNReal

namespace CompactDualSpectrum.PrimeTorus

private theorem integral_normSq_eq (f : C(AddCircle (1 : ℝ), ℂ)) :
    (∫ t, ‖f t‖^2 ∂AddCircle.haarAddCircle) =
    ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f‖^2 := by
  let g := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f
  have h : (∫ t, ‖g t‖^2 ∂AddCircle.haarAddCircle) = ‖g‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) g g).symm
  refine (integral_congr_ae ?_).trans h
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle f] with t ht
  rw [← ht]

private theorem ae_eventually_below_of_haar_energy
    (f : ℕ → C(AddCircle (1 : ℝ), ℂ)) (A : ℕ → ℝ) (hA : ∀ j, 0 < A j)
    (bound : ℕ → ℝ) (hseries : Summable bound)
    (hbound : ∀ j, ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (f j)‖^2 /
      (A j)^2 ≤ bound j) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, ∀ᶠ j in atTop, ‖f j t‖ < A j := by
  let μ := (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
  let bad := fun j ↦ {t | A j ^ 2 ≤ ‖f j t‖^2}
  have hmeas (j : ℕ) : μ (bad j) ≤ ENNReal.ofReal (bound j) := by
    have hi : Integrable (fun t ↦ ‖f j t‖^2) μ :=
      ((f j).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (.of_forall (fun _ ↦ sq_nonneg _)) hi ((A j)^2)
    have : μ.real (bad j) ≤ bound j := calc
      _ ≤ ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (f j)‖^2 / (A j)^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos (hA j))).2
        rw [mul_comm, ← integral_normSq_eq]
        exact h
      _ ≤ _ := hbound j
    rw [← ofReal_measureReal (μ := μ) (s := bad j)]
    exact ENNReal.ofReal_le_ofReal this
  have hBC := ae_eventually_notMem (μ := μ) (s := bad)
    (ne_top_of_le_ne_top hseries.tsum_ofReal_lt_top.ne (ENNReal.tsum_le_tsum hmeas))
  filter_upwards [hBC] with t ht
  filter_upwards [ht] with j hj
  have hsq : ‖f j t‖^2 < A j^2 := lt_of_not_ge hj
  nlinarith [norm_nonneg (f j t), hA j]

/-- For the same compact angular phase at all dyadic iterates, the prime
sum eventually obeys any geometric rate b^j with b^2>2, Haar-almost surely.
The cutoff 4*2^j contains both faithful packet supports. -/
theorem ae_dyadic_prime_haar (W : ℝ → ℝ) {B b : ℝ} (hW : ∀ y, |W y| ≤ B)
    (hb : 0 < b) (hrate : 2 < b^2) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, ∀ᶠ j : ℕ in atTop,
      ‖circlePacket (2^(j+2)) (primeWeight W (2^j)) t‖ < b^j := by
  let q : ℝ := 2 / b^2
  let C : ℝ := 144 * B^2 * Real.log 2 * Real.log 4
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq₀]
    exact (div_lt_one (sq_pos_of_pos hb)).2 hrate
  have hseries : Summable (fun j : ℕ ↦ C * ((j : ℝ)+2) * q^j) := by
    have hlin := summable_pow_mul_geometric_of_norm_lt_one 1 hq₁
    have hconst := (summable_geometric_of_norm_lt_one hq₁).mul_left 2
    apply ((hlin.add hconst).mul_left C).congr
    intro j
    dsimp
    ring
  apply ae_eventually_below_of_haar_energy _ _ (fun _ ↦ pow_pos hb _) _ hseries
  intro j
  have henergy := dyadic_haar_energy (2^(j+2)) W (2^j) B hW
  have hJ : ((2^(j+2) : ℕ) : ℝ) = 4 * (2:ℝ)^j := by push_cast; rw [pow_add]; ring
  have hlog : Real.log ((2^(j+2) : ℕ) : ℝ) = ((j : ℝ)+2) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  apply le_trans (div_le_div_of_nonneg_right henergy (sq_nonneg _))
  rw [hlog, hJ, show (b^j)^2=(b^2)^j by ring]
  dsimp [q,C]
  rw [div_pow]
  apply le_of_eq
  ring

/-- A single full-measure set of phases works simultaneously at every
rate exceeding the square root of 2. -/
theorem ae_all_dyadic_rates (W : ℝ → ℝ) {B : ℝ} (hW : ∀ y, |W y| ≤ B) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, ∀ b : ℝ, Real.sqrt 2 < b →
      ∀ᶠ j : ℕ in atTop, ‖circlePacket (2^(j+2)) (primeWeight W (2^j)) t‖ < b^j := by
  have hcount : ∀ᵐ t ∂AddCircle.haarAddCircle, ∀ q : ℚ, Real.sqrt 2 < (q : ℝ) →
      ∀ᶠ j : ℕ in atTop, ‖circlePacket (2^(j+2)) (primeWeight W (2^j)) t‖ < (q : ℝ)^j := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : Real.sqrt 2 < (q : ℝ)
    · have hpos : 0 < (q : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hq
      have hsq : 2 < (q : ℝ)^2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      exact (ae_dyadic_prime_haar W hW hpos hsq).mono (fun _ ht _ ↦ ht)
    · exact .of_forall (fun _ h ↦ (hq h).elim)
  filter_upwards [hcount] with t ht b hb
  obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb
  filter_upwards [ht q hq] with j hj
  exact hj.trans_le (pow_le_pow_left₀ ((Real.sqrt_nonneg 2).trans hq.le) hqb.le j)

end CompactDualSpectrum.PrimeTorus
#print axioms CompactDualSpectrum.PrimeTorus.ae_dyadic_prime_haar
#print axioms CompactDualSpectrum.PrimeTorus.ae_all_dyadic_rates
