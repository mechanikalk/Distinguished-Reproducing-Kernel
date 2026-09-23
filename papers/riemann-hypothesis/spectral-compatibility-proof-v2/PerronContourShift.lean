import ZetaEpsilonBound
import PerronShiftCriterion
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The Perron contour shift.

`perron_smoothed_moebius` places the smoothed Möbius sum on a line
`Re w = c` with `Re s + c > 1`. To use it on the critical line one moves the
integration line left, to `Re w = δ` with `δ > 0` small. Because `δ > 0` the
pole of the kernel `N^w / w^{k+1}` at `w = 0` is never crossed, so no residue
appears: the shift is a pure Cauchy statement on the strip `δ ≤ Re w ≤ c`.

Two ingredients are formalized here.

* `zetaInvClean`: `1/ζ` with Mathlib's junk value at `1` replaced by the true
  limit `0`. Under RH it is holomorphic on `Re z > 1/2`
  (`differentiableOn_zetaInvClean`, a removable-singularity argument using
  `riemannZeta_residue_one`).
* `vertical_line_integral_shift`: an abstract strip lemma. A function
  holomorphic on a closed vertical strip, integrable on both boundary lines
  and uniformly small on far horizontal segments has equal line integrals on
  the two boundary lines. It is proved from Mathlib's rectangle Cauchy theorem
  and `intervalIntegral_tendsto_integral`.

The application to the Perron integrand is `perron_line_shift` below. -/

namespace CompactDualSpectrum

open MeasureTheory Filter Topology Set Complex
open scoped Interval

/-- `1/ζ` with the junk value at `1` replaced by the true limit `0`. -/
noncomputable def zetaInvClean (z : ℂ) : ℂ := if z = 1 then 0 else (riemannZeta z)⁻¹

theorem zetaInvClean_of_ne {z : ℂ} (h : z ≠ 1) : zetaInvClean z = (riemannZeta z)⁻¹ := by
  simp [zetaInvClean, h]

theorem zetaInvClean_eq_update :
    zetaInvClean = Function.update (fun z => (riemannZeta z)⁻¹) 1 0 := by
  funext z
  by_cases h : z = 1
  · subst h; simp [zetaInvClean]
  · rw [zetaInvClean_of_ne h, Function.update_of_ne h]

/-- The simple pole of `ζ` at `1` makes `1/ζ` vanish there. -/
theorem tendsto_inv_riemannZeta_one :
    Tendsto (fun z => (riemannZeta z)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝 0) := by
    have : Tendsto (fun z : ℂ => z - 1) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto (1 : ℂ)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have h3 : Tendsto (fun z => (z - 1) / ((z - 1) * riemannZeta z)) (𝓝[≠] 1) (𝓝 (0 / 1)) :=
    h1.div riemannZeta_residue_one one_ne_zero
  rw [zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [div_mul_eq_div_div, div_self this, one_div]

/-- Under RH, the cleaned inverse is holomorphic on `Re z > 1/2`. -/
theorem differentiableOn_zetaInvClean (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ zetaInvClean {z : ℂ | 1 / 2 < z.re} := by
  have hev : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ ({1}ᶜ : Set ℂ) → ‖(riemannZeta z)⁻¹‖ ≤ 1 := by
    have := tendsto_inv_riemannZeta_one.eventually (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with z hz hz1
    exact mem_closedBall_zero_iff.mp (hz hz1)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = min r (1 / 4) := ⟨_, rfl⟩
  have hr'pos : 0 < r' := hr' ▸ lt_min hr (by norm_num)
  have hr'r : r' ≤ r := hr' ▸ min_le_left _ _
  have hr'4 : r' ≤ 1 / 4 := hr' ▸ min_le_right _ _
  have hsub : Metric.ball (1 : ℂ) r' ⊆ {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.one_re] at h1
    have h2 := (abs_le.mp h1).1
    show 1 / 2 < z.re
    linarith
  have hdiff : DifferentiableOn ℂ (fun z => (riemannZeta z)⁻¹) ({z : ℂ | 1 / 2 < z.re} \ {1}) := by
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hne := riemannZeta_ne_zero_of_rh hRH hz.1 hz1
    exact ((differentiableAt_riemannZeta hz1).inv hne).differentiableWithinAt
  have hupd : DifferentiableOn ℂ zetaInvClean (Metric.ball (1 : ℂ) r') := by
    rw [zetaInvClean_eq_update, ← tendsto_inv_riemannZeta_one.limUnder_eq]
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds _ hr'pos)
      (hdiff.mono (diff_subset_diff_left hsub)) ⟨1, ?_⟩
    rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    have hd : dist z 1 < r := lt_of_lt_of_le (Metric.mem_ball.mp hz) hr'r
    exact hball hd hz1
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    exact (hupd.differentiableAt (Metric.ball_mem_nhds _ hr'pos)).differentiableWithinAt
  · have hne := riemannZeta_ne_zero_of_rh hRH hz hz1
    have hat : DifferentiableAt ℂ (fun z => (riemannZeta z)⁻¹) z :=
      (differentiableAt_riemannZeta hz1).inv hne
    refine (hat.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hz1] with w hw
    exact zetaInvClean_of_ne hw

/-- Abstract strip lemma: holomorphic on the closed strip, integrable on both
boundary lines, uniformly small on far horizontal segments ⟹ equal line
integrals. Only the rectangle Cauchy theorem is used; no residue occurs. -/
theorem vertical_line_integral_shift {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : DifferentiableOn ℂ F {w : ℂ | a ≤ w.re ∧ w.re ≤ b})
    (ha : Integrable (fun y : ℝ => F (a + y * I)))
    (hb : Integrable (fun y : ℝ => F (b + y * I)))
    {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hdecay : ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc a b,
      ‖F (x + T * I)‖ ≤ g T ∧ ‖F (x + (-T : ℝ) * I)‖ ≤ g T) :
    ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) = ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) := by
  have hrect : ∀ T : ℝ, 0 ≤ T →
      I • ((∫ y in (-T)..T, F (b + y * I)) - ∫ y in (-T)..T, F (a + y * I)) =
        (∫ x in a..b, F (x + T * I)) - ∫ x in a..b, F (x + (-T : ℝ) * I) := by
    intro T _
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, -T⟩ ⟨b, T⟩ ?_
    · dsimp only at h
      rw [smul_sub]
      linear_combination h
    · refine hF.mono fun w hw => ?_
      have h1 := (mem_reProdIm.mp hw).1
      simp only [uIcc_of_le hab, mem_Icc] at h1
      exact h1
  have hlimV : ∀ σ : ℝ, Integrable (fun y : ℝ => F (σ + y * I)) →
      Tendsto (fun T : ℝ => ∫ y in (-T)..T, F (σ + y * I)) atTop
        (𝓝 (∫ y : ℝ, F ((σ : ℂ) + (y : ℂ) * I))) :=
    fun σ h => intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id
  have hlimH : Tendsto (fun T : ℝ =>
      (∫ x in a..b, F (x + T * I)) - ∫ x in a..b, F (x + (-T : ℝ) * I)) atTop (𝓝 0) := by
    have hg' : Tendsto (fun T => 2 * (g T * |b - a|)) atTop (𝓝 0) := by
      simpa using (hg.mul_const |b - a|).const_mul 2
    refine squeeze_zero_norm' ?_ hg'
    filter_upwards [hdecay] with T hT
    have hI : ∀ x ∈ Ι a b, x ∈ Icc a b := fun x hx =>
      Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hx)
    have h1 : ‖∫ x in a..b, F (x + T * I)‖ ≤ g T * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => (hT x (hI x hx)).1
    have h2 : ‖∫ x in a..b, F (x + (-T : ℝ) * I)‖ ≤ g T * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => (hT x (hI x hx)).2
    calc ‖(∫ x in a..b, F (x + T * I)) - ∫ x in a..b, F (x + (-T : ℝ) * I)‖
        ≤ ‖∫ x in a..b, F (x + T * I)‖ + ‖∫ x in a..b, F (x + (-T : ℝ) * I)‖ := norm_sub_le _ _
      _ ≤ g T * |b - a| + g T * |b - a| := add_le_add h1 h2
      _ = 2 * (g T * |b - a|) := by ring
  have hlim1 : Tendsto (fun T : ℝ =>
      I • ((∫ y in (-T)..T, F (b + y * I)) - ∫ y in (-T)..T, F (a + y * I))) atTop
      (𝓝 (I • ((∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) - ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))) :=
    ((hlimV b hb).sub (hlimV a ha)).const_smul I
  have hlim2 : Tendsto (fun T : ℝ =>
      I • ((∫ y in (-T)..T, F (b + y * I)) - ∫ y in (-T)..T, F (a + y * I))) atTop (𝓝 0) := by
    refine hlimH.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact (hrect T hT).symm
  have h := tendsto_nhds_unique hlim1 hlim2
  rw [smul_eq_mul, mul_eq_zero, sub_eq_zero] at h
  exact (h.resolve_left I_ne_zero).symm


/-! ## Application to the Perron integrand

Everything below is stated on a general closed strip `a ≤ Re w ≤ b` and a
general base point `s`, subject to `1/2 + 2δ ≤ Re s + a` and `Re s + b ≤ 2`
(so that `s + w` stays in the region of the `ε`-bound). The strip may contain
`w = 0`; the integrand is then holomorphic on the strip minus `0`. -/

/-- The Perron integrand in the shift variable `w`, with the cleaned inverse. -/
noncomputable def perronIntegrand (s : ℂ) (N k : ℕ) (w : ℂ) : ℂ :=
  zetaInvClean (s + w) * ((N : ℂ) ^ w / w ^ (k + 1))

theorem perronStrip_isCompact (a b t : ℝ) :
    IsCompact {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ |w.im + t| ≤ 2} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ |w.im + t| ≤ 2} =
        {w : ℂ | a ≤ w.re} ∩ ({w : ℂ | w.re ≤ b} ∩ {w : ℂ | |w.im + t| ≤ 2}) := by
      ext w; simp only [mem_setOf_eq, mem_inter_iff]
    rw [this]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |a| + |b| + |t| + 2)).subset
      fun w hw => ?_
    obtain ⟨h1, h2, h3⟩ := hw
    rw [mem_closedBall_zero_iff]
    have h4 := Complex.norm_le_abs_re_add_abs_im w
    have h5 : |w.re| ≤ |a| + |b| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    have h6 : |w.im| ≤ |w.im + t| + |t| := by
      have h := abs_sub (w.im + t) t
      rwa [add_sub_cancel_right] at h
    linarith

/-- Uniform growth bound for the cleaned inverse on a vertical strip to the
right of the critical line: the ε-bound far from the real axis, compactness
near it. -/
theorem zetaInvClean_strip_bound (hRH : RiemannHypothesis) {δ a b : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) {s : ℂ} (hlo : 1 / 2 + 2 * δ ≤ s.re + a) (hhi : s.re + b ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖zetaInvClean (s + w)‖ ≤ C * (|w.im| + (|s.im| + 4)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hfar⟩ := inv_riemannZeta_eps_bound hRH hδ hδ' (ε := 1 / 2) (by norm_num)
  have hcont : ContinuousOn (fun w => zetaInvClean (s + w))
      {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ |w.im + s.im| ≤ 2} := by
    refine (differentiableOn_zetaInvClean hRH).continuousOn.comp
      (continuous_const.add continuous_id).continuousOn ?_
    intro w hw
    show 1 / 2 < (s + w).re
    rw [Complex.add_re]
    linarith [hw.1]
  obtain ⟨C₂, hnear⟩ := IsCompact.exists_bound_of_continuousOn (perronStrip_isCompact a b s.im) hcont
  refine ⟨C₁ + |C₂|, by positivity, fun w h1 h2 => ?_⟩
  have hP1 : 1 ≤ (|w.im| + (|s.im| + 4)) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg w.im, abs_nonneg s.im]) (by norm_num)
  have hPn : 0 ≤ (|w.im| + (|s.im| + 4)) ^ (1 / 2 : ℝ) := by positivity
  by_cases hfarcase : 2 ≤ |(s + w).im|
  · have hre : (s + w).re = s.re + w.re := Complex.add_re _ _
    have hne : s + w ≠ 1 := by
      intro h
      rw [h] at hfarcase
      norm_num at hfarcase
    rw [zetaInvClean_of_ne hne]
    have hb := hfar (s + w) (by rw [hre]; linarith) (by rw [hre]; linarith) hfarcase
    have him : |(s + w).im| + 4 ≤ |w.im| + (|s.im| + 4) := by
      rw [Complex.add_im]
      linarith [abs_add_le s.im w.im]
    calc ‖(riemannZeta (s + w))⁻¹‖ ≤ C₁ * (|(s + w).im| + 4) ^ (1 / 2 : ℝ) := hb
      _ ≤ C₁ * (|w.im| + (|s.im| + 4)) ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ (C₁ + |C₂|) * (|w.im| + (|s.im| + 4)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C₂]) hPn
  · have hw : w ∈ {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ |w.im + s.im| ≤ 2} := by
      refine ⟨h1, h2, ?_⟩
      rw [not_le, Complex.add_im] at hfarcase
      rw [add_comm]
      exact hfarcase.le
    calc ‖zetaInvClean (s + w)‖ ≤ C₂ := hnear w hw
      _ ≤ |C₂| := le_abs_self _
      _ = |C₂| * 1 := (mul_one _).symm
      _ ≤ |C₂| * (|w.im| + (|s.im| + 4)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)
      _ ≤ (C₁ + |C₂|) * (|w.im| + (|s.im| + 4)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hPn

theorem differentiableOn_perronIntegrand (hRH : RiemannHypothesis) {a b : ℝ} {s : ℂ}
    (hlo : 1 / 2 < s.re + a) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    DifferentiableOn ℂ (perronIntegrand s N k) ({w : ℂ | a ≤ w.re ∧ w.re ≤ b} \ {0}) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : DifferentiableOn ℂ (fun w => zetaInvClean (s + w))
      ({w : ℂ | a ≤ w.re ∧ w.re ≤ b} \ {0}) := by
    refine (differentiableOn_zetaInvClean hRH).comp
      ((differentiable_id (𝕜 := ℂ)).const_add s).differentiableOn ?_
    intro w hw
    show 1 / 2 < (s + w).re
    rw [Complex.add_re]
    linarith [hw.1.1]
  have h2 : Differentiable ℂ fun w : ℂ => (N : ℂ) ^ w :=
    (differentiable_id (𝕜 := ℂ)).const_cpow (Or.inl hN0)
  unfold perronIntegrand
  refine h1.mul (h2.differentiableOn.div ((differentiable_id (𝕜 := ℂ)).pow _).differentiableOn ?_)
  intro w hw
  exact pow_ne_zero _ hw.2

/-- Growth bound for the integrand on the strip, uniform in `N`. -/
theorem norm_perronIntegrand_le (hRH : RiemannHypothesis) {δ a b : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) {s : ℂ} (hlo : 1 / 2 + 2 * δ ≤ s.re + a) (hhi : s.re + b ≤ 2) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖perronIntegrand s N k w‖ ≤
        C * (|w.im| + (|s.im| + 4)) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ w.re / ‖w‖ ^ (k + 1)) := by
  obtain ⟨C, hC, hb⟩ := zetaInvClean_strip_bound hRH hδ hδ' hlo hhi
  refine ⟨C, hC, fun N hN w h1 h2 => ?_⟩
  unfold perronIntegrand
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (by omega)]
  exact mul_le_mul_of_nonneg_right (hb w h1 h2) (by positivity)

theorem perronLine_inv_two_pi (σ y : ℝ) :
    perronLine σ (1 / (2 * Real.pi) * y) = (σ : ℂ) + (y : ℂ) * I := by
  unfold perronLine
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem perronLine_neg (c t : ℝ) : perronLine (-c) (-t) = -perronLine c t := by
  unfold perronLine
  push_cast
  ring

/-- The shift-integrability criterion on a line `Re w = σ` of either sign. -/
theorem integrable_polynomial_div_perronLine_pow' {σ A C : ℝ} (hσ : σ ≠ 0) (hA : 0 ≤ A)
    (hC : 1 ≤ C) {k : ℕ} (hk : A < k) :
    Integrable (fun t : ℝ => (|t| + C) ^ A / ‖perronLine σ t‖ ^ (k + 1)) := by
  rcases lt_or_gt_of_ne hσ with h | h
  · have := (integrable_polynomial_div_perronLine_pow (neg_pos.mpr h) hA hC hk).comp_neg
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    show (|-t| + C) ^ A / ‖perronLine (-σ) (-t)‖ ^ (k + 1) = _
    rw [abs_neg, perronLine_neg, norm_neg]
  · exact integrable_polynomial_div_perronLine_pow h hA hC hk

theorem integrable_perronIntegrand_line (hRH : RiemannHypothesis) {δ a b : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) {s : ℂ} (hlo : 1 / 2 + 2 * δ ≤ s.re + a) (hhi : s.re + b ≤ 2) {N : ℕ}
    (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ0 : σ ≠ 0) (hσ1 : a ≤ σ) (hσ2 : σ ≤ b) :
    Integrable (fun y : ℝ => perronIntegrand s N k ((σ : ℂ) + (y : ℂ) * I)) := by
  obtain ⟨C, hC, hb⟩ := norm_perronIntegrand_le hRH hδ hδ' hlo hhi k
  have hK : 1 ≤ |s.im| + 4 := by linarith [abs_nonneg s.im]
  have hk' : (1 / 2 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 := integrable_polynomial_div_perronLine_pow' hσ0 (by norm_num : (0 : ℝ) ≤ 1 / 2) hK hk'
  have hR : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have h1 := (h0.comp_mul_left' hR).const_mul (C * (N : ℝ) ^ σ * (2 * Real.pi) ^ (1 / 2 : ℝ))
  refine h1.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine (differentiableOn_perronIntegrand hRH (a := a) (b := b) (s := s) (by linarith) hN
      k).continuousOn.comp_continuous (by fun_prop) ?_
    intro y
    refine ⟨?_, ?_⟩
    · show a ≤ ((σ : ℂ) + (y : ℂ) * I).re ∧ ((σ : ℂ) + (y : ℂ) * I).re ≤ b
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact ⟨hσ1, hσ2⟩
    · intro h
      have := congrArg Complex.re h
      simp at this
      exact hσ0 this
  · refine Filter.Eventually.of_forall fun y => ?_
    have hre : ((σ : ℂ) + (y : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
    have hw := hb N hN _ (by rw [hre]; exact hσ1) (by rw [hre]; exact hσ2)
    rw [hre, him] at hw
    rw [perronLine_inv_two_pi]
    refine hw.trans ?_
    have hpi : 0 < 2 * Real.pi := by positivity
    have hy : |1 / (2 * Real.pi) * y| = |y| / (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      ring
    rw [hy]
    have hkey : (|y| + (|s.im| + 4)) ^ (1 / 2 : ℝ) ≤
        (2 * Real.pi) ^ (1 / 2 : ℝ) * (|y| / (2 * Real.pi) + (|s.im| + 4)) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow hpi.le (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hcancel : 2 * Real.pi * (|y| / (2 * Real.pi)) = |y| := by field_simp
      rw [mul_add, hcancel]
      nlinarith [mul_nonneg (by linarith [Real.two_le_pi] : (0 : ℝ) ≤ 2 * Real.pi - 1)
        (by linarith : (0 : ℝ) ≤ |s.im| + 4)]
    have hnn : 0 ≤ (N : ℝ) ^ σ / ‖(σ : ℂ) + (y : ℂ) * I‖ ^ (k + 1) := by positivity
    calc C * (|y| + (|s.im| + 4)) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ σ / ‖(σ : ℂ) + (y : ℂ) * I‖ ^ (k + 1))
        ≤ C * ((2 * Real.pi) ^ (1 / 2 : ℝ) * (|y| / (2 * Real.pi) + (|s.im| + 4)) ^ (1 / 2 : ℝ)) *
          ((N : ℝ) ^ σ / ‖(σ : ℂ) + (y : ℂ) * I‖ ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hC.le) hnn
      _ = _ := by ring

/-- Decay of the integrand on far horizontal segments of the strip. -/
theorem perronIntegrand_decay (hRH : RiemannHypothesis) {δ a b : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) {s : ℂ} (hlo : 1 / 2 + 2 * δ ≤ s.re + a) (hhi : s.re + b ≤ 2) {N : ℕ}
    (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ T x : ℝ, 1 ≤ T → x ∈ Icc a b →
      ‖perronIntegrand s N k ((x : ℂ) + (T : ℂ) * I)‖ ≤ g T ∧
      ‖perronIntegrand s N k ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ g T := by
  obtain ⟨C, hC, hb⟩ := norm_perronIntegrand_le hRH hδ hδ' hlo hhi k
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |s.im| + 4 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; linarith [abs_nonneg s.im]
  have hK0 : 0 ≤ K := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun T => C * (N : ℝ) ^ b * (T + K) ^ (1 / 2 : ℝ) / (max T 1) ^ (k + 1), ?_, ?_⟩
  · have hlim : Tendsto (fun T : ℝ => (C * (N : ℝ) ^ b * (2 : ℝ) ^ (1 / 2 : ℝ)) * T ^ (-(3 / 2) : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
        (C * (N : ℝ) ^ b * (2 : ℝ) ^ (1 / 2 : ℝ))
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 0] with T hT
      exact div_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity))
        (Real.rpow_nonneg (by linarith) _)) (pow_nonneg (le_max_of_le_right zero_le_one) _)
    · filter_upwards [eventually_ge_atTop (max 1 K)] with T hT
      have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
      have hTK : K ≤ T := le_trans (le_max_right _ _) hT
      have hT0 : 0 < T := by linarith
      rw [max_eq_left hT1]
      have h1 : (T + K) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hT0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h2 : T ^ 2 ≤ T ^ (k + 1) := pow_le_pow_right₀ hT1 (by omega)
      have h3 : T ^ (-(3 / 2) : ℝ) = T ^ (1 / 2 : ℝ) / T ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_sub hT0]
        norm_num
      rw [h3]
      calc C * (N : ℝ) ^ b * (T + K) ^ (1 / 2 : ℝ) / T ^ (k + 1)
          ≤ C * (N : ℝ) ^ b * ((2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) / T ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))
              (by positivity) h2
        _ = _ := by ring
  · intro T x hT hx
    have hT0 : 0 ≤ T := by linarith
    have key : ∀ w : ℂ, w.re = x → |w.im| = T →
        ‖perronIntegrand s N k w‖ ≤ C * (N : ℝ) ^ b * (T + K) ^ (1 / 2 : ℝ) / (max T 1) ^ (k + 1) := by
      intro w hre him
      have hb' := hb N hN w (hre ▸ hx.1) (hre ▸ hx.2)
      rw [hre, him, ← hK] at hb'
      refine hb'.trans ?_
      have hnorm : max T 1 ≤ ‖w‖ := by
        rw [max_eq_left hT]
        exact him ▸ Complex.abs_im_le_norm w
      have hNx : (N : ℝ) ^ x ≤ (N : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hN1 hx.2
      have hden : (max T 1) ^ (k + 1) ≤ ‖w‖ ^ (k + 1) :=
        pow_le_pow_left₀ (le_max_of_le_right zero_le_one) hnorm _
      have hmaxpos : 0 < (max T 1) ^ (k + 1) := pow_pos (lt_max_of_lt_right one_pos) _
      calc C * (T + K) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ x / ‖w‖ ^ (k + 1))
          ≤ C * (T + K) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ b / (max T 1) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hNx hmaxpos hden)
              (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))
        _ = _ := by ring
    constructor
    · refine key _ (by simp) ?_
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      exact abs_of_nonneg hT0
    · refine key _ (by simp) ?_
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add, add_zero, abs_neg]
      exact abs_of_nonneg hT0

/-- Reparametrisation of a line integral by `perronLine`. -/
theorem integral_perronLine_eq (F : ℂ → ℂ) (σ : ℝ) :
    ∫ t : ℝ, F (perronLine σ t) =
      |(2 * Real.pi)⁻¹| • ∫ y : ℝ, F ((σ : ℂ) + (y : ℂ) * I) := by
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I)) (2 * Real.pi)
  refine Eq.trans ?_ h
  congr 1
  funext t
  show F (perronLine σ t) = F ((σ : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * I)
  congr 1
  unfold perronLine
  push_cast
  ring

/-- The contour shift in the `y`-parametrization, on a strip to the right of `0`. -/
theorem perronIntegrand_line_shift (hRH : RiemannHypothesis) {δ a b : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hlo : 1 / 2 + 2 * δ ≤ s.re + a)
    (hhi : s.re + b ≤ 2) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    ∫ y : ℝ, perronIntegrand s N k ((a : ℂ) + (y : ℂ) * I) =
      ∫ y : ℝ, perronIntegrand s N k ((b : ℂ) + (y : ℂ) * I) := by
  obtain ⟨g, hg, hdecay⟩ := perronIntegrand_decay hRH hδ hδ' hlo hhi hN hk
  refine vertical_line_integral_shift hab ?_
    (integrable_perronIntegrand_line hRH hδ hδ' hlo hhi hN hk ha.ne' le_rfl hab)
    (integrable_perronIntegrand_line hRH hδ hδ' hlo hhi hN hk (by linarith : b ≠ 0) hab le_rfl)
    hg ?_
  · have h := differentiableOn_perronIntegrand hRH (a := a) (b := b) (s := s) (by linarith) hN k
    rwa [diff_singleton_eq_self (fun h0 => by
      have : a ≤ (0 : ℂ).re := h0.1
      rw [Complex.zero_re] at this
      linarith)] at h
  · filter_upwards [eventually_ge_atTop 1] with T hT
    exact fun x hx => hdecay T x hT hx

/-- The Perron contour shift: for `1/2 + 2δ ≤ Re s + a`, `Re s + b ≤ 2`, `0 < a ≤ b`,
under RH the `k`-smoothed Perron integral may be moved from `Re w = b` to
`Re w = a`. No residue appears because the kernel pole `w = 0` is never
crossed. -/
theorem perron_line_shift (hRH : RiemannHypothesis) {δ a b : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hlo : 1 / 2 + 2 * δ ≤ s.re + a)
    (hhi : s.re + b ≤ 2) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t : ℝ, perronIntegrand s N k (perronLine b t) =
      ∫ t : ℝ, perronIntegrand s N k (perronLine a t) := by
  rw [integral_perronLine_eq, integral_perronLine_eq,
    perronIntegrand_line_shift hRH hδ hδ' ha hab hlo hhi hN hk]

/-- `perron_smoothed_moebius` moved to a line `Re w = δ` just right of `0`,
for `s` on the critical line. -/
theorem perron_smoothed_moebius_critical (hRH : RiemannHypothesis) {δ c : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) (hc : 1 / 2 < c) (hc' : c ≤ 3 / 2) {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ}
    (hN : 2 ≤ N) :
    ((Real.log N : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 N,
        moebiusC n * ((1 - Real.log n / Real.log N : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
      ∫ t : ℝ, zetaInvClean (s + perronLine δ t) *
        ((N : ℂ) ^ (perronLine δ t) / (perronLine δ t) ^ 2) := by
  rw [perron_smoothed_moebius (by linarith : 0 < c) (by rw [hs]; linarith) hN]
  have h1 : (fun t : ℝ => (riemannZeta (s + perronLine c t))⁻¹ *
      ((N : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2)) =
      fun t => perronIntegrand s N 1 (perronLine c t) := by
    funext t
    unfold perronIntegrand
    rw [zetaInvClean_of_ne]
    intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, hs, perronLine_re] at this
    simp at this
    linarith
  rw [h1, perron_line_shift hRH (δ := δ / 2) (by positivity) (by linarith) hδ (by linarith)
    (by rw [hs]; linarith) (by rw [hs]; linarith) (by omega) le_rfl]
  rfl

end CompactDualSpectrum

#print axioms CompactDualSpectrum.differentiableOn_zetaInvClean
#print axioms CompactDualSpectrum.vertical_line_integral_shift
#print axioms CompactDualSpectrum.perron_line_shift
#print axioms CompactDualSpectrum.perron_smoothed_moebius_critical
