import ManuscriptCompactCancellation
import ManuscriptCompactRecurrent

noncomputable section
open Filter
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

private theorem extend_tail_bound {C : ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ‖manuscriptCompactPrimeSum x‖ ≤ C) :
    ∃ B : ℝ, ∀ x : ℝ, 4 ≤ x → ‖manuscriptCompactPrimeSum x‖ ≤ B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨max C (355 * Real.sqrt T), fun x hx ↦ ?_⟩
  by_cases hTx : T ≤ x
  · exact (hT x hTx).trans (le_max_left ..)
  · exact (manuscriptCompactPrimeSum_le_355_sqrt hx).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge hTx)) (by norm_num)).trans (le_max_right ..))

/-- A single constant on the whole real half-line exists exactly when the
values at the integer squares are bounded for all sufficiently large integers. -/
theorem manuscript_compact_uniform_iff_square_tail :
    (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → ‖manuscriptCompactPrimeSum x‖ ≤ C) ↔
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ ≤ C := by
  rw [← manuscript_compact_bounded_tail_iff_integer_squares]
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,(eventually_ge_atTop (4:ℝ)).mono fun x hx ↦ hC x hx⟩
  · rintro ⟨C,hC⟩
    exact extend_tail_bound hC

/-- The cofinal prime-square bias gives a necessary lower bound on any uniform constant. -/
theorem manuscript_compact_uniform_constant_lower {C : ℝ}
    (hC : ∀ x : ℝ, 4 ≤ x → ‖manuscriptCompactPrimeSum x‖ ≤ C) :
    2 - Real.sqrt 2 ≤ C := by
  obtain ⟨u, _, _, hu, _, h⟩ := manuscript_signed_compact_subsequence
  have hb := le_of_tendsto h.norm (Filter.Eventually.of_forall fun n ↦ hC (u n) (hu n))
  have hs : Real.sqrt 2 - 2 ≤ 0 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hs, neg_sub] using hb

/-- Boundedness of the compact sum is equivalent to an explicit rate of
cancellation between the zero frequency and the remaining retained frequencies. -/
theorem manuscript_compact_uniform_iff_relative_rate :
    (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → ‖manuscriptCompactPrimeSum x‖ ≤ C) ↔
      ∃ A : ℝ, ∀ᶠ x : ℝ in atTop,
        Real.sqrt x * ‖manuscriptNonzeroModes x / manuscriptZeroMode x + 1‖ ≤ A := by
  obtain ⟨c,hc,hlo⟩ := manuscriptOrbit_zero_sqrt_lower
  let b := (2 - Real.sqrt 2)/4
  have hb : 0 ≤ b := by
    dsimp [b]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hhi {x : ℝ} (hx : 0 < x) :
      ‖manuscriptZeroMode x‖ ≤ (b * (16*Real.log 4))*Real.sqrt x := by
    rw [manuscriptZeroMode, manuscriptOrbit_zero_eq_shellMass, mul_assoc]
    exact mul_le_mul_of_nonneg_left (manuscriptShellMass_le hx) hb
  have rat {x : ℝ} (hn : manuscriptZeroMode x ≠ 0) :
      ‖manuscriptNonzeroModes x / manuscriptZeroMode x + 1‖ =
        ‖manuscriptCompactPrimeSum x‖ / ‖manuscriptZeroMode x‖ := by
    rw [← norm_div, ← manuscriptNonzeroModes_add_zero, add_div, div_self hn]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨(max C 0)/c,?_⟩
    filter_upwards [hlo,eventually_ge_atTop (4:ℝ)] with x hZ hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    change c * Real.sqrt x ≤ ‖manuscriptZeroMode x‖ at hZ
    have hp := (mul_pos hc hs).trans_le hZ
    rw [rat (norm_pos_iff.mp hp), ← mul_div_assoc, div_le_div_iff₀ hp hc]
    calc
      _ = ‖manuscriptCompactPrimeSum x‖ * (c * Real.sqrt x) := by ring
      _ ≤ max C 0 * ‖manuscriptZeroMode x‖ := mul_le_mul ((hC x hx).trans (le_max_left ..))
          hZ (mul_pos hc hs).le (le_max_right ..)
  · rintro ⟨A,hA⟩
    apply extend_tail_bound (C := max A 0 * (b * (16*Real.log 4)))
    filter_upwards [hlo,hA,eventually_gt_atTop (0:ℝ)] with x hZ hA hx
    have hs := Real.sqrt_pos.mpr hx
    change c * Real.sqrt x ≤ ‖manuscriptZeroMode x‖ at hZ
    have hp := (mul_pos hc hs).trans_le hZ
    rw [rat (norm_pos_iff.mp hp), ← mul_div_assoc, div_le_iff₀ hp] at hA
    apply (mul_le_mul_iff_of_pos_right hs).mp
    calc
      _ = Real.sqrt x * ‖manuscriptCompactPrimeSum x‖ := mul_comm ..
      _ ≤ A * ‖manuscriptZeroMode x‖ := hA
      _ ≤ max A 0 * ((b * (16*Real.log 4))*Real.sqrt x) :=
        mul_le_mul (le_max_left ..) (hhi hx) hp.le (le_max_right ..)
      _ = _ := by ring

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_uniform_iff_square_tail
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_uniform_iff_relative_rate
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_uniform_constant_lower
