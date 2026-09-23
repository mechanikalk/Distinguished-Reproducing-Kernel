import ThreeCircles

/-! The `t^ε` bound for `1/ζ` to the right of the critical line under RH.

Three circles centred at `2 + it`: on the inner disk (radius `1/2`, inside
`Re s ≥ 3/2`) the logarithm of `ζ` is bounded by a constant; on the outer
disk (radius `3/2 - 3δ/2`, inside `Re s > 1/2 + δ`) it is `O(log t)` by
Borel–Carathéodory. Interpolation gives `|log ζ(s)| ≤ K (log t)^θ` with
`θ < 1` on `1/2 + 2δ ≤ Re s ≤ 2` (`inv_riemannZeta_le_exp_log_rpow`), hence
`|1/ζ(s)| ≤ C_ε (|Im s| + 4)^ε` for every `ε > 0` (`inv_riemannZeta_eps_bound`).
This is the input the Báez-Duarte `L²` estimate consumes. -/

noncomputable section

namespace CompactDualSpectrum

open Complex Metric Set

/-- `‖log w‖ ≤ |log ‖w‖| + π`. -/
theorem norm_clog_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im]
  exact add_le_add le_rfl (abs_arg_le_pi w)

/-- Young-type inequality: `K x^θ ≤ ε x + C` for all `x ≥ 0`, when `θ < 1`. -/
theorem exists_rpow_le_linear {K θ ε : ℝ} (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → K * x ^ θ ≤ ε * x + C := by
  set T : ℝ := (K / ε) ^ (1 / (1 - θ)) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨K * T ^ θ, by positivity, fun x hx => ?_⟩
  rcases le_or_gt x T with hxT | hxT
  · have : x ^ θ ≤ T ^ θ := Real.rpow_le_rpow hx hxT hθ0
    nlinarith [mul_le_mul_of_nonneg_left this hK, mul_nonneg hε.le hx]
  · have hxpos : 0 < x := hT0.trans_lt hxT
    have h1θ : 0 < 1 - θ := by linarith
    -- `x^(1-θ) > T^(1-θ) = K/ε`
    have hTpow : T ^ (1 - θ) = K / ε := by
      rw [hT, ← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
    have hxpow : K / ε < x ^ (1 - θ) := by
      rw [← hTpow]
      exact Real.rpow_lt_rpow hT0 hxT h1θ
    have hsplit : x = x ^ (1 - θ) * x ^ θ := by
      rw [← Real.rpow_add hxpos]
      simp
    have hxθ : 0 ≤ x ^ θ := by positivity
    have : K < ε * x ^ (1 - θ) := by
      rw [div_lt_iff₀ hε] at hxpow
      linarith
    calc K * x ^ θ ≤ ε * x ^ (1 - θ) * x ^ θ := mul_le_mul_of_nonneg_right this.le hxθ
      _ = ε * x := by rw [mul_assoc, ← hsplit]
      _ ≤ ε * x + K * T ^ θ := le_add_of_nonneg_right (by positivity)

/-- Geometry of the disk centred at `2 + it` of radius `3/2 - δ`. -/
theorem ball_geometry {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (s : ℂ) (hst : 2 ≤ |s.im|)
    {z : ℂ} (hz : z ∈ ball (⟨2, s.im⟩ : ℂ) (3 / 2 - δ)) :
    1 / 2 + δ < z.re ∧ z ≠ 1 ∧ |s.im| / 4 ≤ |z.im| ∧ ‖z‖ ≤ |s.im| + 4 := by
  have hd : ‖z - ⟨2, s.im⟩‖ < 3 / 2 - δ := by rwa [mem_ball, dist_eq_norm] at hz
  have hre := abs_re_le_norm (z - ⟨2, s.im⟩)
  have him := abs_im_le_norm (z - ⟨2, s.im⟩)
  simp only [sub_re, sub_im] at hre him
  have h1 : 1 / 2 + δ < z.re := by
    have := neg_abs_le (z.re - 2)
    linarith
  have h3 : |s.im| / 4 ≤ |z.im| := by
    have := abs_sub_abs_le_abs_sub s.im z.im
    rw [abs_sub_comm] at this
    linarith
  have h2 : z ≠ 1 := by
    intro h
    rw [h, one_im, abs_zero] at h3
    linarith
  have h4 : ‖z‖ ≤ |s.im| + 4 := by
    have hzc : ‖z‖ ≤ ‖(⟨2, s.im⟩ : ℂ)‖ + ‖z - ⟨2, s.im⟩‖ := by
      calc ‖z‖ = ‖(⟨2, s.im⟩ : ℂ) + (z - ⟨2, s.im⟩)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have hcn : ‖(⟨2, s.im⟩ : ℂ)‖ ≤ 2 + |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im (⟨2, s.im⟩ : ℂ)
      simpa using this
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- `|ζ(z)| ≤ 4(|Im s| + 4)` on the disk centred at `2 + i Im s` of radius `3/2 - δ`. -/
theorem norm_riemannZeta_le_on_disk {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (s : ℂ)
    (hst : 2 ≤ |s.im|) {z : ℂ} (hz : z ∈ ball (⟨2, s.im⟩ : ℂ) (3 / 2 - δ)) :
    ‖riemannZeta z‖ ≤ 4 * (|s.im| + 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := ball_geometry hδ hδ' s hst hz
  have hzre : 0 < z.re := by linarith
  have hz1 : ‖z - 1‖ ≥ |s.im| / 4 := by
    have := abs_im_le_norm (z - 1)
    rw [sub_im, one_im, sub_zero] at this
    linarith
  have hb := norm_riemannZeta_le hzre h2
  have hb1 : 1 / ‖z - 1‖ ≤ 2 := by
    have hs4 : 0 < |s.im| / 4 := by linarith
    calc 1 / ‖z - 1‖ ≤ 1 / (|s.im| / 4) := one_div_le_one_div_of_le hs4 hz1
      _ = 4 / |s.im| := by rw [one_div_div]
      _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hb2 : 1 / z.re ≤ 2 := by rw [div_le_iff₀ hzre]; linarith
  calc ‖riemannZeta z‖ ≤ ‖z‖ * (1 / ‖z - 1‖ + 1 / z.re) := hb
    _ ≤ (|s.im| + 4) * (2 + 2) := by gcongr
    _ = 4 * (|s.im| + 4) := by ring

/-- `3/8 ≤ |ζ(2 + it)| ≤ 8/3`. -/
theorem norm_riemannZeta_two_bounds (t : ℝ) :
    3 / 8 ≤ ‖riemannZeta (⟨2, t⟩ : ℂ)‖ ∧ ‖riemannZeta (⟨2, t⟩ : ℂ)‖ ≤ 8 / 3 := by
  have hcre : (⟨2, t⟩ : ℂ).re = 2 := rfl
  have hpi := Real.pi_le_four
  have hpi2 := Real.two_le_pi
  have hpisq : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hpisq' : 4 ≤ Real.pi ^ 2 := by nlinarith
  constructor
  · have h := norm_inv_riemannZeta_le_of_re_two hcre
    have hζ0 : riemannZeta (⟨2, t⟩ : ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by rw [hcre]; norm_num)
    rw [norm_inv] at h
    have hpos : 0 < ‖riemannZeta (⟨2, t⟩ : ℂ)‖ := norm_pos_iff.mpr hζ0
    rw [inv_le_comm₀ hpos (by positivity)] at h
    calc (3 / 8 : ℝ) ≤ (Real.pi ^ 2 / 6)⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) (by positivity)]
          linarith
      _ ≤ _ := h
  · have h := norm_riemannZeta_le_re_of_one_lt (w := (⟨2, t⟩ : ℂ)) (by rw [hcre]; norm_num)
    rw [hcre] at h
    refine h.trans ?_
    rw [show ((2 : ℝ) : ℂ) = 2 by norm_num, riemannZeta_two,
      show ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    linarith

/-- The principal logarithm of `ζ(2 + it)` has norm at most `5`. -/
theorem norm_clog_riemannZeta_two_le (t : ℝ) : ‖Complex.log (riemannZeta (⟨2, t⟩ : ℂ))‖ ≤ 5 := by
  obtain ⟨hlo, hhi⟩ := norm_riemannZeta_two_bounds t
  have hpos : 0 < ‖riemannZeta (⟨2, t⟩ : ℂ)‖ := by linarith
  refine (norm_clog_le _).trans ?_
  have he := Real.exp_one_gt_d9
  have hlog1 : |Real.log ‖riemannZeta (⟨2, t⟩ : ℂ)‖| ≤ 1 := by
    rw [abs_le]
    constructor
    · rw [Real.le_log_iff_exp_le hpos, Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) hpos]
      calc ‖riemannZeta (⟨2, t⟩ : ℂ)‖⁻¹ ≤ (3 / 8 : ℝ)⁻¹ := by
            rw [inv_le_inv₀ hpos (by norm_num)]; exact hlo
        _ ≤ Real.exp 1 := by norm_num; linarith
    · rw [Real.log_le_iff_le_exp hpos]
      linarith
  linarith [Real.pi_le_four]

/-- `|ζ(z)| ≤ 14` for `5/4 < Re z < 11/4`. -/
theorem norm_riemannZeta_le_fourteen {z : ℂ} (h1 : 5 / 4 < z.re) (h2 : z.re < 11 / 4) :
    ‖riemannZeta z‖ ≤ 14 := by
  have hz : ‖riemannZeta z‖ ≤ (riemannZeta (z.re : ℂ)).re :=
    norm_riemannZeta_le_re_of_one_lt (by linarith)
  refine hz.trans ((Complex.re_le_norm _).trans ?_)
  have h3 := norm_riemannZeta_le (s := (z.re : ℂ)) (by simp; linarith) (by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith)
  have e1 : ‖(z.re : ℂ)‖ = z.re := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have e2 : ‖(z.re : ℂ) - 1‖ = z.re - 1 := by
    rw [show (z.re : ℂ) - 1 = ((z.re - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [e1, e2, Complex.ofReal_re] at h3
  refine h3.trans ?_
  have ha : 1 / (z.re - 1) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hb : 1 / z.re ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- `|log ζ(s)| ≤ K (log(|Im s| + 4))^θ` with `θ < 1`, under RH, on the region
`1/2 + 2δ ≤ Re s ≤ 2`, `|Im s| ≥ 2`; stated for `1/ζ` through `exp`. -/
theorem inv_riemannZeta_le_exp_log_rpow (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) :
    ∃ K θ : ℝ, 0 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ s : ℂ, 1 / 2 + 2 * δ ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ Real.exp (K * (Real.log (|s.im| + 4)) ^ θ) := by
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 1 / 2 := ⟨_, rfl⟩
  obtain ⟨r₃, hr₃⟩ : ∃ r₃ : ℝ, r₃ = 3 / 2 - 3 * δ / 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 / 2 - δ := ⟨_, rfl⟩
  have h₁₃ : r₁ < r₃ := by rw [hr₁, hr₃]; linarith
  have h₃R : r₃ < R := by rw [hr₃, hR]; linarith
  have hr₁0 : 0 < r₁ := by rw [hr₁]; norm_num
  have hRpos : 0 < R := hr₁0.trans (h₁₃.trans h₃R)
  have hlog13 : 0 < Real.log r₃ - Real.log r₁ := by linarith [Real.log_lt_log hr₁0 h₁₃]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ,
      θ = (Real.log (3 / 2 - 2 * δ) - Real.log r₁) / (Real.log r₃ - Real.log r₁) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    apply div_nonneg _ hlog13.le
    linarith [Real.log_le_log hr₁0 (by rw [hr₁]; linarith : r₁ ≤ 3 / 2 - 2 * δ)]
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hlog13]
    linarith [Real.log_lt_log (by linarith : (0 : ℝ) < 3 / 2 - 2 * δ)
      (by rw [hr₃]; linarith : 3 / 2 - 2 * δ < r₃)]
  have hpi := Real.two_le_pi
  have hpi4 := Real.pi_le_four
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 5 + 4 * Real.log (112 / 3) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 5 + 24 / δ := ⟨_, rfl⟩
  have hK₁1 : 1 ≤ K₁ := by
    have : 0 ≤ Real.log (112 / 3) := Real.log_nonneg (by norm_num)
    rw [hK₁]; linarith
  have hK₂1 : 1 ≤ K₂ := by
    rw [hK₂]
    have : 0 < 24 / δ := by positivity
    linarith
  refine ⟨K₁ * K₂ ^ θ, θ, by positivity, hθ0, hθ1, fun s hs1 hs2 hst => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ⟨2, s.im⟩ := ⟨_, rfl⟩
  have hcre : c.re = 2 := by rw [hc]
  have hcim : c.im = s.im := by rw [hc]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log (|s.im| + 4) := ⟨_, rfl⟩
  have hΛ1 : 1 < Λ := by
    rw [hΛ, ← Real.exp_lt_exp, Real.exp_log (by linarith)]
    linarith [Real.exp_one_lt_d9]
  -- the disk and the logarithm
  have hgeom : ∀ z ∈ ball c R,
      1 / 2 + δ < z.re ∧ z ≠ 1 ∧ |s.im| / 4 ≤ |z.im| ∧ ‖z‖ ≤ |s.im| + 4 := by
    intro z hz
    rw [hc, hR] at hz
    exact ball_geometry hδ (by linarith) s hst hz
  have hdiff : DifferentiableOn ℂ riemannZeta (ball c R) := fun z hz =>
    (differentiableAt_riemannZeta (hgeom z hz).2.1).differentiableWithinAt
  have hne : ∀ z ∈ ball c R, riemannZeta z ≠ 0 := fun z hz =>
    riemannZeta_ne_zero_of_rh hRH (by linarith [(hgeom z hz).1]) (hgeom z hz).2.1
  obtain ⟨L, hL, hexp, hLc⟩ := exists_log_of_ball' hRpos hdiff hne
  have hζc : 3 / 8 ≤ ‖riemannZeta c‖ := by rw [hc]; exact (norm_riemannZeta_two_bounds s.im).1
  have hLc5 : ‖L c‖ ≤ 5 := by rw [hLc, hc]; exact norm_clog_riemannZeta_two_le s.im
  -- outer disk
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (32 / 3) * (|s.im| + 4) := ⟨_, rfl⟩
  have hK₀1 : 1 < K₀ := by rw [hK₀]; nlinarith [abs_nonneg s.im]
  have hK₀pos : 0 < K₀ := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log K₀ := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; exact Real.log_pos hK₀1
  have hbound : ∀ z ∈ ball c R, ‖riemannZeta z‖ ≤ ‖riemannZeta c‖ * Real.exp M := by
    intro z hz
    rw [hc, hR] at hz
    have hζz := norm_riemannZeta_le_on_disk hδ (by linarith) s hst hz
    rw [hM, Real.exp_log hK₀pos, hK₀]
    calc ‖riemannZeta z‖ ≤ 4 * (|s.im| + 4) := hζz
      _ = (3 / 8) * ((32 / 3) * (|s.im| + 4)) := by ring
      _ ≤ ‖riemannZeta c‖ * ((32 / 3) * (|s.im| + 4)) := by gcongr
  have hM_le : M ≤ 3 + Λ := by
    rw [hM, hK₀, Real.log_mul (by norm_num) (by positivity), hΛ]
    have hlog : Real.log (32 / 3) ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have := Real.exp_one_gt_d9
      nlinarith [Real.exp_pos 1]
    linarith
  have houter : ∀ w ∈ closedBall c r₃, ‖L w‖ ≤ K₂ * Λ := by
    intro w hw
    have hn : ‖w - c‖ ≤ r₃ := mem_closedBall_iff_norm.mp hw
    have hwz : w - c ∈ ball 0 R := by
      rw [mem_ball_zero_iff]
      exact hn.trans_lt h₃R
    have h := norm_log_sub_le hRpos hL hexp hMpos hbound hwz
    rw [add_sub_cancel] at h
    have hfrac : 2 * M * ‖w - c‖ / (R - ‖w - c‖) ≤ 6 * M / δ := by
      have hpos : 0 < R - ‖w - c‖ := by linarith
      rw [div_le_div_iff₀ hpos hδ]
      rw [hr₃] at hn
      rw [hR]
      nlinarith [mul_nonneg hMpos.le (mul_nonneg (sub_nonneg.mpr hn) (by linarith : (0 : ℝ) ≤ 6 + 2 * δ)),
        mul_nonneg hMpos.le (sq_nonneg δ)]
    have e : K₂ * Λ = 5 * Λ + 24 * Λ / δ := by rw [hK₂]; ring
    have h6 : 6 * M / δ ≤ 24 * Λ / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      linarith
    calc ‖L w‖ = ‖L c + (L w - L c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖L c‖ + ‖L w - L c‖ := norm_add_le _ _
      _ ≤ 5 + 6 * M / δ := add_le_add hLc5 (h.trans hfrac)
      _ ≤ K₂ * Λ := by rw [e]; linarith
  -- inner disk
  have hinner : ∀ w ∈ closedBall c r₁, ‖L w‖ ≤ K₁ := by
    intro w hw
    have h34 : (3 / 4 : ℝ) ≤ R := by rw [hR]; linarith
    have hL' : DifferentiableOn ℂ L (ball c (3 / 4)) := hL.mono (ball_subset_ball h34)
    have hexp' : ∀ z ∈ ball c (3 / 4), exp (L z) = riemannZeta z :=
      fun z hz => hexp z (ball_subset_ball h34 hz)
    obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = Real.log (112 / 3) := ⟨_, rfl⟩
    have hM'pos : 0 < M' := by rw [hM']; exact Real.log_pos (by norm_num)
    have hbound' : ∀ z ∈ ball c (3 / 4), ‖riemannZeta z‖ ≤ ‖riemannZeta c‖ * Real.exp M' := by
      intro z hz
      have hd : ‖z - c‖ < 3 / 4 := by rwa [mem_ball, dist_eq_norm] at hz
      have hre := abs_re_le_norm (z - c)
      rw [sub_re, hcre] at hre
      have hzre : 5 / 4 < z.re := by
        have := neg_abs_le (z.re - 2)
        linarith
      have hzre' : z.re < 11 / 4 := by
        have := le_abs_self (z.re - 2)
        linarith
      rw [hM', Real.exp_log (by positivity)]
      calc ‖riemannZeta z‖ ≤ 14 := norm_riemannZeta_le_fourteen hzre hzre'
        _ = (3 / 8) * (112 / 3) := by norm_num
        _ ≤ ‖riemannZeta c‖ * (112 / 3) := by gcongr
    have hn : ‖w - c‖ ≤ 1 / 2 := by
      have := mem_closedBall_iff_norm.mp hw
      rwa [hr₁] at this
    have hwz : w - c ∈ ball 0 (3 / 4) := by
      rw [mem_ball_zero_iff]
      linarith
    have h := norm_log_sub_le (by norm_num : (0 : ℝ) < 3 / 4) hL' hexp' hM'pos hbound' hwz
    rw [add_sub_cancel] at h
    have hfrac : 2 * M' * ‖w - c‖ / (3 / 4 - ‖w - c‖) ≤ 4 * M' := by
      have hpos : 0 < 3 / 4 - ‖w - c‖ := by linarith
      rw [div_le_iff₀ hpos]
      nlinarith [norm_nonneg (w - c), hM'pos.le]
    calc ‖L w‖ = ‖L c + (L w - L c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖L c‖ + ‖L w - L c‖ := norm_add_le _ _
      _ ≤ 5 + 4 * M' := add_le_add hLc5 (h.trans hfrac)
      _ = K₁ := by rw [hK₁, hM']
  -- the point `s`
  have hsc : s - c = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hc]
  have hsn : ‖s - c‖ = 2 - s.re := by
    rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hsR : s ∈ ball c R := by
    rw [mem_ball, dist_eq_norm, hsn, hR]
    linarith
  have hΛpos : 0 ≤ Λ := by linarith
  have hone : (1 : ℝ) ≤ K₂ ^ θ * Λ ^ θ := by
    have h1 : (1 : ℝ) ≤ K₂ ^ θ := by
      have := Real.rpow_le_rpow_of_exponent_le hK₂1 hθ0
      rwa [Real.rpow_zero] at this
    have h2 : (1 : ℝ) ≤ Λ ^ θ := by
      have := Real.rpow_le_rpow_of_exponent_le hΛ1.le hθ0
      rwa [Real.rpow_zero] at this
    nlinarith
  have hLs : ‖L s‖ ≤ K₁ * K₂ ^ θ * Λ ^ θ := by
    rcases le_or_gt (3 / 2 : ℝ) s.re with h32 | h32
    · have hmem : s ∈ closedBall c r₁ := by
        rw [mem_closedBall, dist_eq_norm, hsn, hr₁]
        linarith
      calc ‖L s‖ ≤ K₁ := hinner s hmem
        _ = K₁ * 1 := (mul_one _).symm
        _ ≤ K₁ * (K₂ ^ θ * Λ ^ θ) := by gcongr
        _ = K₁ * K₂ ^ θ * Λ ^ θ := by ring
    · have hw₁ : r₁ ≤ ‖s - c‖ := by rw [hsn, hr₁]; linarith
      have hw₃ : ‖s - c‖ ≤ r₃ := by rw [hsn, hr₃]; linarith
      have hK₂Λ1 : 1 ≤ K₂ * Λ := by nlinarith
      have htc := three_circles hr₁0 h₁₃ h₃R hL (a := K₁) (b := K₂ * Λ) hinner houter hw₁ hw₃
      obtain ⟨θs, hθs⟩ : ∃ θs : ℝ,
          θs = (Real.log ‖s - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁) := ⟨_, rfl⟩
      rw [← hθs] at htc
      have hθs0 : 0 ≤ θs := by
        rw [hθs]
        apply div_nonneg _ hlog13.le
        linarith [Real.log_le_log hr₁0 hw₁]
      have hθsθ : θs ≤ θ := by
        rw [hθs, hθ]
        apply div_le_div_of_nonneg_right _ hlog13.le
        have : ‖s - c‖ ≤ 3 / 2 - 2 * δ := by rw [hsn]; linarith
        linarith [Real.log_le_log (hr₁0.trans_le hw₁) this]
      have hpow1 : K₁ ^ (1 - θs) ≤ K₁ := by
        have := Real.rpow_le_rpow_of_exponent_le hK₁1 (by linarith : 1 - θs ≤ 1)
        rwa [Real.rpow_one] at this
      have hpow2 : (K₂ * Λ) ^ θs ≤ (K₂ * Λ) ^ θ := Real.rpow_le_rpow_of_exponent_le hK₂Λ1 hθsθ
      calc ‖L s‖ ≤ K₁ ^ (1 - θs) * (K₂ * Λ) ^ θs := htc
        _ ≤ K₁ * (K₂ * Λ) ^ θ := mul_le_mul hpow1 hpow2 (by positivity) (by linarith)
        _ = K₁ * K₂ ^ θ * Λ ^ θ := by rw [Real.mul_rpow (by linarith) hΛpos]; ring
  -- conclude
  have hζs : ‖riemannZeta s‖ = Real.exp (L s).re := by rw [← hexp s hsR, norm_exp]
  rw [norm_inv, hζs, ← Real.exp_neg, Real.exp_le_exp, hΛ] at *
  rw [← hΛ]
  have : -(L s).re ≤ ‖L s‖ := by
    have := abs_re_le_norm (L s)
    linarith [neg_abs_le (L s).re]
  linarith

/-- The `t^ε` bound: under RH, for every `ε > 0`, `|1/ζ(s)| ≤ C_ε (|Im s|+4)^ε` on
`1/2 + 2δ ≤ Re s ≤ 2`, `|Im s| ≥ 2`. -/
theorem inv_riemannZeta_eps_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + 2 * δ ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * (|s.im| + 4) ^ ε := by
  obtain ⟨K, θ, hK, hθ0, hθ1, hmain⟩ := inv_riemannZeta_le_exp_log_rpow hRH hδ hδ'
  obtain ⟨C₀, _, hyoung⟩ := exists_rpow_le_linear hK hθ0 hθ1 hε
  refine ⟨Real.exp C₀, Real.exp_pos _, fun s h1 h2 h3 => ?_⟩
  refine (hmain s h1 h2 h3).trans ?_
  have hΛ : 0 ≤ Real.log (|s.im| + 4) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  calc Real.exp (K * Real.log (|s.im| + 4) ^ θ)
      ≤ Real.exp (ε * Real.log (|s.im| + 4) + C₀) := Real.exp_le_exp.mpr (hyoung _ hΛ)
    _ = Real.exp C₀ * (|s.im| + 4) ^ ε := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by linarith [abs_nonneg s.im]), mul_comm ε]
        ring

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.inv_riemannZeta_le_exp_log_rpow
#print axioms CompactDualSpectrum.inv_riemannZeta_eps_bound
