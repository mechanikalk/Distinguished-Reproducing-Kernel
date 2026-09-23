import ZetaInverseGrowth
import Mathlib.Analysis.Complex.Hadamard

/-! Hadamard's three-circle theorem, transported from Mathlib's three-lines
theorem through the exponential map, together with the auxiliary bounds used
to apply it to a logarithm of `ζ`:

* `three_circles`: for `g` holomorphic on `ball c R` and `r₁ < r₂ < r₃ < R`,
  `‖g w‖ ≤ a^{1-θ} b^{θ}` on `‖w - c‖ = r₂`, with `θ = log(r₂/r₁)/log(r₃/r₁)`;
* `exists_log_of_ball'`: a holomorphic logarithm normalised to the principal
  value at the centre;
* `norm_log_sub_le`: Borel–Carathéodory for the logarithm itself;
* `norm_riemannZeta_le_re_of_one_lt`: `|ζ(w)| ≤ ζ(Re w)` for `Re w > 1`. -/

noncomputable section

namespace CompactDualSpectrum

open Complex Metric Set

open Complex.HadamardThreeLines in
/-- Hadamard's three-circle theorem. -/
theorem three_circles {c : ℂ} {R r₁ r₃ : ℝ} (h₁ : 0 < r₁) (h₁₃ : r₁ < r₃) (h₃R : r₃ < R)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball c R)) {a b : ℝ}
    (ha : ∀ w ∈ closedBall c r₁, ‖g w‖ ≤ a) (hb : ∀ w ∈ closedBall c r₃, ‖g w‖ ≤ b)
    {w : ℂ} (hw₁ : r₁ ≤ ‖w - c‖) (hw₃ : ‖w - c‖ ≤ r₃) :
    ‖g w‖ ≤ a ^ (1 - (Real.log ‖w - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) *
      b ^ ((Real.log ‖w - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) := by
  have h₃ : 0 < r₃ := h₁.trans h₁₃
  have hul : Real.log r₁ < Real.log r₃ := Real.log_lt_log h₁ h₁₃
  let f : ℂ → ℂ := fun z => g (c + exp z)
  have hmap : ∀ z ∈ verticalClosedStrip (Real.log r₁) (Real.log r₃),
      c + exp z ∈ closedBall c r₃ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_exp]
    have : z.re ≤ Real.log r₃ := hz.2
    calc Real.exp z.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr this
      _ = r₃ := Real.exp_log h₃
  have hsub : closedBall c r₃ ⊆ ball c R := closedBall_subset_ball h₃R
  have hd : DiffContOnCl ℂ f (verticalStrip (Real.log r₁) (Real.log r₃)) := by
    refine DifferentiableOn.diffContOnCl ?_
    have hcl : closure (verticalStrip (Real.log r₁) (Real.log r₃)) ⊆
        verticalClosedStrip (Real.log r₁) (Real.log r₃) :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
    intro z hz
    have hz' := hcl hz
    have hgd : DifferentiableAt ℂ g (c + exp z) :=
      hg.differentiableAt (isOpen_ball.mem_nhds (hsub (hmap z hz')))
    exact (hgd.comp z ((differentiableAt_id.cexp).const_add c)).differentiableWithinAt
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip (Real.log r₁) (Real.log r₃)) := by
    obtain ⟨K, hK⟩ := (isCompact_closedBall c r₃).exists_bound_of_continuousOn
      (hg.continuousOn.mono hsub)
    exact ⟨K, by
      rintro _ ⟨z, hz, rfl⟩
      exact hK _ (hmap z hz)⟩
  have ha' : ∀ z ∈ re ⁻¹' {Real.log r₁}, ‖f z‖ ≤ a := by
    intro z hz
    have hz' : z.re = Real.log r₁ := hz
    apply ha
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_exp, hz', Real.exp_log h₁]
  have hb' : ∀ z ∈ re ⁻¹' {Real.log r₃}, ‖f z‖ ≤ b := by
    intro z hz
    have hz' : z.re = Real.log r₃ := hz
    apply hb
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_exp, hz', Real.exp_log h₃]
  have hwc : w - c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw₁
    linarith
  have hz₀ : Complex.log (w - c) ∈ verticalClosedStrip (Real.log r₁) (Real.log r₃) := by
    change (Complex.log (w - c)).re ∈ Icc (Real.log r₁) (Real.log r₃)
    rw [log_re]
    exact ⟨Real.log_le_log h₁ hw₁, Real.log_le_log (h₁.trans_le hw₁) hw₃⟩
  have key := norm_le_interp_of_mem_verticalClosedStrip' hul hz₀ hd hB ha' hb'
  simp only [f, exp_log hwc, add_sub_cancel, log_re] at key
  exact key

/-- A holomorphic logarithm normalised to the principal value at the centre. -/
theorem exists_log_of_ball' {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball c R) ∧ (∀ z ∈ ball c R, exp (L z) = f z) ∧
      L c = Complex.log (f c) := by
  obtain ⟨L₀, hL₀, hexp⟩ := exists_log_of_ball hf hne
  have hc : c ∈ ball c R := mem_ball_self hR
  have h : exp (L₀ c) = exp (Complex.log (f c)) := by rw [hexp c hc, exp_log (hne c hc)]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
  refine ⟨fun z => L₀ z - n * (2 * Real.pi * I), hL₀.sub_const _, fun z hz => ?_, ?_⟩
  · rw [exp_sub, hexp z hz, exp_int_mul_two_pi_mul_I, div_one]
  · simp only
    rw [hn]
    ring

/-- Borel–Carathéodory for the logarithm: on the disk of radius `‖z‖ < R`,
`‖L(c+z) - L c‖ ≤ 2 M ‖z‖/(R - ‖z‖)` when `log|f| - log|f c| ≤ M` on the disk. -/
theorem norm_log_sub_le {c : ℂ} {R : ℝ} (hR : 0 < R) {f L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball c R)) (hexp : ∀ z ∈ ball c R, exp (L z) = f z)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ z ∈ ball c R, ‖f z‖ ≤ ‖f c‖ * Real.exp M)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖L (c + z) - L c‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := by
  have hc : c ∈ ball c R := mem_ball_self hR
  let F : ℂ → ℂ := fun z => L (c + z) - L c
  have hF : DifferentiableOn ℂ F (ball 0 R) := by
    have : DifferentiableOn ℂ (fun z => L (c + z)) (ball 0 R) := by
      refine hL.comp (differentiableOn_id.const_add c) ?_
      intro z hz
      simpa [dist_eq_norm] using mem_ball_zero_iff.mp hz
    exact this.sub_const _
  have hnorm : ∀ z ∈ ball c R, ‖f z‖ = Real.exp (L z).re := by
    intro z hz
    rw [← hexp z hz, norm_exp]
  have hF₁ : MapsTo F (ball 0 R) {z | z.re ≤ M} := by
    intro z hz
    have hcz : c + z ∈ ball c R := by simpa [dist_eq_norm] using mem_ball_zero_iff.mp hz
    have h1 := hbound (c + z) hcz
    rw [hnorm _ hcz, hnorm c hc, ← Real.exp_add] at h1
    have := Real.exp_le_exp.mp h1
    simp only [F, mem_setOf_eq, sub_re]
    linarith
  exact borelCaratheodory_zero hM hF hF₁ hR hz (by simp [F])

/-- `|ζ(w)| ≤ ζ(Re w)` for `Re w > 1`, from the Dirichlet series. -/
theorem norm_riemannZeta_le_re_of_one_lt {w : ℂ} (hw : 1 < w.re) :
    ‖riemannZeta w‖ ≤ (riemannZeta (w.re : ℂ)).re := by
  have hwr : 1 < (w.re : ℂ).re := by simpa using hw
  have hs : LSeriesSummable (1 : ℕ → ℂ) w := LSeriesSummable_one_iff.mpr hw
  have hsr : LSeriesSummable (1 : ℕ → ℂ) (w.re : ℂ) := LSeriesSummable_one_iff.mpr hwr
  rw [← LSeries_one_eq_riemannZeta hw, ← LSeries_one_eq_riemannZeta hwr, LSeries, LSeries]
  have hterm : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) w n‖ =
      (LSeries.term (1 : ℕ → ℂ) (w.re : ℂ) n).re := by
    intro n
    rw [LSeries.norm_term_eq]
    simp only [LSeries.term]
    split_ifs with h
    · simp
    · rw [Pi.one_apply, norm_one, show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_one, ← Complex.ofReal_div,
        Complex.ofReal_re]
  calc ‖∑' n, LSeries.term (1 : ℕ → ℂ) w n‖
      ≤ ∑' n, ‖LSeries.term (1 : ℕ → ℂ) w n‖ := norm_tsum_le_tsum_norm hs.norm
    _ = ∑' n, (LSeries.term (1 : ℕ → ℂ) (w.re : ℂ) n).re := tsum_congr hterm
    _ = (∑' n, LSeries.term (1 : ℕ → ℂ) (w.re : ℂ) n).re := (Complex.re_tsum hsr).symm

/-- `ζ(3/2) ≤ 4`, from the polynomial growth bound. -/
theorem riemannZeta_three_halves_re_le : (riemannZeta ((3 / 2 : ℝ) : ℂ)).re ≤ 4 := by
  have h := norm_riemannZeta_le (s := ((3 / 2 : ℝ) : ℂ)) (by norm_num) (by
    intro h
    have := congrArg Complex.re h
    norm_num at this)
  refine (Complex.re_le_norm _).trans (h.trans ?_)
  have h1 : ‖((3 / 2 : ℝ) : ℂ)‖ = 3 / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h2 : ‖((3 / 2 : ℝ) : ℂ) - 1‖ = 1 / 2 := by
    rw [show ((3 / 2 : ℝ) : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  rw [h1, h2]
  norm_num

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.three_circles
#print axioms CompactDualSpectrum.exists_log_of_ball'
#print axioms CompactDualSpectrum.norm_log_sub_le
#print axioms CompactDualSpectrum.norm_riemannZeta_le_re_of_one_lt
