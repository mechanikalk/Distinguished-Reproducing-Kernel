import ManuscriptDyadicRate
import CompactPrimeTorus

noncomputable section
open Filter Finset MeasureTheory CompactDualHeight
open scoped Topology

namespace CompactDualSpectrum.FloorIteration
open PrimeTorus

/-- The manuscript's normalized count, extended to the compact angular variable
by the characters of the ordinary split primes. -/
def normalizedSplitCircle (x : ℝ) : C(AddCircle (1 : ℝ), ℂ) :=
  (x : ℂ)⁻¹ • circlePacket ⌊2*x⌋₊ (fun p ↦ 2 * Real.log p * manuscriptWindow (p/x))

theorem normalizedSplitCircle_zero (x : ℝ) :
    normalizedSplitCircle x 0 = ((splitWindow manuscriptWindow x / x : ℝ) : ℂ) := by
  simp only [normalizedSplitCircle, ContinuousMap.smul_apply, smul_eq_mul, identity_value,
    splitWindow, primeSum, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]

private theorem circle_cutoff {x Y : ℝ} (hx : 0 < x) (hY : 2*x ≤ Y) :
    circlePacket ⌊2*x⌋₊ (fun p ↦ 2 * Real.log p * manuscriptWindow (p/x)) =
    circlePacket ⌊Y⌋₊ (fun p ↦ 2 * Real.log p * manuscriptWindow (p/x)) := by
  unfold circlePacket
  apply sum_subset
  · intro p hp
    obtain ⟨hm, hs⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,
      (mem_Ioc.mp hm).2.trans (Nat.floor_mono hY)⟩, hs⟩
  · intro p hp hnot
    have hw : manuscriptWindow (p/x) = 0 := by
      by_contra hw
      exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1,
        Nat.le_floor ((div_le_iff₀ hx).mp (manuscriptWindow_support hw).2)⟩, (mem_filter.mp hp).2⟩)
    ext t
    simp [hw]

/-- The dyadic relation on the whole compact circle with the common completed cutoff. -/
theorem compact_split_step {x : ℝ} (hx : 0 < x) :
    (x : ℂ)⁻¹ • circlePacket ⌊4*x⌋₊ (primeWeight manuscriptWindow x) =
       (2 : ℂ) • (normalizedSplitCircle x - normalizedSplitCircle (2*x)) := by
  rw [normalizedSplitCircle, normalizedSplitCircle, circle_cutoff hx (show 2*x ≤ 4*x by linarith),
    circle_cutoff (by linarith : 0 < 2*x) (show 2*(2*x) ≤ 4*x by linarith)]
  simp only [circlePacket, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, primeWeight,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_inv_rev]
  ring

/-- Completed, signed prime sums along the doubling orbit in the compact circle. -/
def compactSplitLadder (x : ℝ) (m : ℕ) : C(AddCircle (1 : ℝ), ℂ) :=
  ∑ j ∈ range m, (((2:ℝ)^j*x : ℝ) : ℂ)⁻¹ •
    circlePacket ⌊4*(2^j*x)⌋₊ (primeWeight manuscriptWindow (2^j*x))

theorem compactSplitLadder_eq {x : ℝ} (hx : 0 < x) (m : ℕ) :
    compactSplitLadder x m = (2:ℂ) •
      (normalizedSplitCircle x - normalizedSplitCircle (2^m*x)) := by
  induction m with
  | zero => simp [compactSplitLadder]
  | succ m ih =>
    unfold compactSplitLadder at ih ⊢
    rw [sum_range_succ, ih, compact_split_step (by positivity : 0 < (2:ℝ)^m*x),
      show (2:ℝ)^(m+1)*x = 2*(2^m*x) by ring]
    ext t
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
    ring

private theorem circle_energy_bound {x : ℝ} (hx : 4 ≤ x) :
    ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (normalizedSplitCircle x)‖^2 ≤
      64 * (Real.log (2*x)/x) * (splitWindow manuscriptWindow x/x) := by
  have hx0 : 0 < x := by linarith
  let a := fun p : ℕ ↦ 2*Real.log p*manuscriptWindow (p/x)
  have hb : (∑ p ∈ splitPrimes ⌊2*x⌋₊, a p ^ 2) ≤ 64*Real.log (2*x)*splitWindow manuscriptWindow x := by
    unfold splitWindow primeSum
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    have hprime := (mem_filter.mp hp).2.1
    have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hpx := (Nat.le_floor_iff (a := 2*x) (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hl := Real.log_le_log hp0 hpx
    have ha : 0 ≤ a p := mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
      (manuscriptWindow_nonneg _)
    have ha' : a p ≤ 64 * Real.log (2*x) := by
      calc
        _ ≤ 2 * Real.log p * 32 := mul_le_mul_of_nonneg_left (manuscriptWindow_le_thirtyTwo _)
          (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
        _ ≤ _ := by linarith
    exact (sq (a p)) ▸ mul_le_mul_of_nonneg_right ha' ha
  rw [normalizedSplitCircle, map_smul, norm_smul, mul_pow, haar_parseval, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc
    _ ≤ x⁻¹^2 * (64*Real.log (2*x)*splitWindow manuscriptWindow x) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by ring

/-- The normalized unsigned angular packet vanishes in Haar mean square. Its
arithmetic value tends to the strictly positive density of the split primes. -/
theorem normalizedSplitCircle_haar_limit :
    Tendsto (fun x ↦ ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (normalizedSplitCircle x))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (2*x)/x) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h' := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
    convert h'.const_mul 2 using 1
    · funext x
      simp only [Function.comp_apply, id_eq]
      ring
    · ring
  have he := ((hlog.const_mul 64).mul tendsto_manuscript_splitWindow_div)
  have hs : Tendsto (fun x ↦ ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (normalizedSplitCircle x)‖^2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ ↦ sq_nonneg _))
      ((eventually_ge_atTop (4:ℝ)).mono fun _ hx ↦ circle_energy_bound hx) (by simpa using he)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hs

theorem compactSplitLadder_haar_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m ↦ ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (compactSplitLadder x m))
      atTop (𝓝 ((2:ℂ) • ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (normalizedSplitCircle x))) := by
  have hy := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hx
  have h := ((tendsto_const_nhds (x := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (normalizedSplitCircle x))).sub (normalizedSplitCircle_haar_limit.comp hy)).const_smul (2:ℂ)
  simpa only [compactSplitLadder_eq hx, map_smul, map_sub, sub_zero, Function.comp_def] using h

theorem compactSplitLadder_identity_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m ↦ compactSplitLadder x m 0) atTop
      (𝓝 ((2:ℂ) * (normalizedSplitCircle x 0 - (∫ y : ℝ in Set.Ioi 0, manuscriptWindow y)))) := by
  have hy := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hx
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_manuscript_splitWindow_div.comp hy)
  simpa only [compactSplitLadder_eq hx, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.sub_apply, normalizedSplitCircle_zero, Function.comp_def] using
    (tendsto_const_nhds.sub h).const_mul (2:ℂ)

/-- The all-scale centered arithmetic bound in the question would prove RH. -/
theorem riemannHypothesis_of_manuscript_count_discrepancy
    (h : ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
      |splitWindow manuscriptWindow x - (∫ y : ℝ in Set.Ioi 0, manuscriptWindow y)*x| ≤ C * Real.sqrt x) :
    RiemannHypothesis :=
  riemannHypothesis_of_manuscript_split_bound (manuscript_signed_sqrt_iff_count_discrepancy.mpr h)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.compact_split_step
#print axioms CompactDualSpectrum.FloorIteration.compactSplitLadder_eq
#print axioms CompactDualSpectrum.FloorIteration.normalizedSplitCircle_haar_limit
#print axioms CompactDualSpectrum.FloorIteration.compactSplitLadder_haar_limit
#print axioms CompactDualSpectrum.FloorIteration.compactSplitLadder_identity_limit
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_manuscript_count_discrepancy
