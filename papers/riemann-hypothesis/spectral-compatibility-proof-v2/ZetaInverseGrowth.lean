import ZetaGrowth
import ScaleSemigroup
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! Growth of `1/ζ` to the right of the critical line under RH, by
Borel–Carathéodory.

* `exists_log_of_ball`: a nonvanishing holomorphic function on a disk has a
  holomorphic logarithm (from Mathlib's primitives on disks).
* `norm_inv_le_of_log`: Borel–Carathéodory applied to that logarithm bounds
  `1/f` on a smaller concentric disk by the sup of `log|f|` on the larger one.
* `riemannZeta_ne_zero_of_rh`: RH gives nonvanishing on `Re s > 1/2`, `s ≠ 1`.
* `norm_inv_riemannZeta_le_of_re_two`: the Möbius series bounds `1/ζ` on
  `Re s = 2` by `ζ(2)`.

These are the ingredients of a polynomial bound `|1/ζ(s)| ≪ |t|^A` on
`Re s ≥ 1/2 + δ` under RH. The sharper `|t|^ε` bound needs the Hadamard
three-circle interpolation on top of this and is not carried out here. -/

noncomputable section

namespace CompactDualSpectrum

open Complex Metric Set

/-- A nonvanishing holomorphic function on a disk has a holomorphic logarithm. -/
theorem exists_log_of_ball {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball c R))
    (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball c R) ∧ ∀ z ∈ ball c R, exp (L z) = f z := by
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨fun _ => 0, differentiableOn_const 0, fun z hz => ?_⟩
    exact absurd hz (by simp [ball_eq_empty.mpr hR])
  have hfa : AnalyticOnNhd ℂ f (ball c R) := hf.analyticOnNhd isOpen_ball
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c R) :=
    hfa.deriv.differentiableOn.div hf hne
  obtain ⟨g, hg⟩ := hq.isExactOn_ball
  have hgd : DifferentiableOn ℂ g (ball c R) := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  -- `f · exp(-g)` has zero derivative on the disk, hence is constant.
  let h : ℂ → ℂ := fun z => f z * exp (-g z)
  have hh : DifferentiableOn ℂ h (ball c R) :=
    hf.mul ((hgd.neg).cexp)
  have hderiv : ∀ z ∈ ball c R, deriv h z = 0 := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgz : HasDerivAt g (deriv f z / f z) z := hg z hz
    have hexp : HasDerivAt (fun w => exp (-g w)) (exp (-g z) * (-(deriv f z / f z))) z :=
      (hgz.neg).cexp
    have hh' : HasDerivAt h
        (deriv f z * exp (-g z) + f z * (exp (-g z) * -(deriv f z / f z))) z := hfz.mul hexp
    rw [hh'.deriv]
    field_simp [hne z hz]
    ring
  obtain ⟨K, hK⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    hh (fun z hz => hderiv z hz)
  have hK0 : K ≠ 0 := by
    have hc : c ∈ ball c R := mem_ball_self hR
    rw [← hK c hc]
    exact mul_ne_zero (hne c hc) (exp_ne_zero _)
  refine ⟨fun z => g z + log K, hgd.add_const _, fun z hz => ?_⟩
  have := hK z hz
  simp only [h] at this
  rw [exp_add, exp_log hK0, ← this]
  have hcancel : exp (g z) * exp (-g z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (f z) * hcancel

/-- Borel–Carathéodory for a logarithm: `|1/f| ≤ |1/f c| · exp(2 M' r/(R-r))`
on the closed disk of radius `r`, where `M'` bounds `log|f| - log|f c|` on the
open disk of radius `R`. -/
theorem norm_inv_le_of_log {c : ℂ} {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R) {f L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball c R)) (hexp : ∀ z ∈ ball c R, exp (L z) = f z)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ z ∈ ball c R, ‖f z‖ ≤ ‖f c‖ * Real.exp M)
    {s : ℂ} (hs : s ∈ closedBall c r) :
    ‖(f s)⁻¹‖ ≤ ‖(f c)⁻¹‖ * Real.exp (2 * M * r / (R - r)) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hc : c ∈ ball c R := mem_ball_self hR
  have hfc : f c ≠ 0 := by rw [← hexp c hc]; exact exp_ne_zero _
  -- the normalised logarithm on the centred disk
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
  have hz : s - c ∈ ball 0 R := by
    rw [mem_ball_zero_iff]
    exact (mem_closedBall_iff_norm.mp hs).trans_lt hrR
  have hBC := borelCaratheodory_zero hM hF hF₁ hR hz (by simp [F])
  -- transfer the bound on `‖F (s - c)‖` to `1/f s`
  have hsc : c + (s - c) = s := by ring
  have hsmem : s ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]
    exact (mem_closedBall_iff_norm.mp hs).trans_lt hrR
  have hfs : f s ≠ 0 := by rw [← hexp s hsmem]; exact exp_ne_zero _
  rw [norm_inv, norm_inv, hnorm s hsmem, hnorm c hc, ← Real.exp_neg, ← Real.exp_neg,
    ← Real.exp_add, Real.exp_le_exp]
  have hre : -(L s).re = -(F (s - c)).re - (L c).re := by
    simp only [F, hsc, sub_re]
    ring
  rw [hre]
  have h1 : -(F (s - c)).re ≤ ‖F (s - c)‖ := by
    have := abs_re_le_norm (F (s - c))
    linarith [neg_abs_le (F (s - c)).re]
  have h2 : ‖F (s - c)‖ ≤ 2 * M * r / (R - r) := by
    refine hBC.trans ?_
    have hn : ‖s - c‖ ≤ r := mem_closedBall_iff_norm.mp hs
    have hpos : 0 < R - r := by linarith
    have hpos' : 0 < R - ‖s - c‖ := by linarith
    rw [div_le_div_iff₀ hpos' hpos]
    nlinarith [mul_nonneg (mul_nonneg hM.le hR.le) (sub_nonneg.mpr hn)]
  linarith

/-- RH gives nonvanishing of `ζ` on `Re s > 1/2` away from the pole. -/
theorem riemannZeta_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re] at hre
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    norm_num at hre
    linarith
  have := hRH s hz htriv hs1
  linarith

/-- On `Re s = 2` the Möbius series bounds `1/ζ` by `ζ(2) = π²/6`. -/
theorem norm_inv_riemannZeta_le_of_re_two {c : ℂ} (hc : c.re = 2) :
    ‖(riemannZeta c)⁻¹‖ ≤ Real.pi ^ 2 / 6 := by
  have h2 : 1 < c.re := by rw [hc]; norm_num
  have hinv : (riemannZeta c)⁻¹ =
      LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) c :=
    (eq_inv_of_mul_eq_one_right (riemannZeta_mul_moebius h2)).symm
  have hs2 : LSeriesSummable (1 : ℕ → ℂ) 2 :=
    LSeriesSummable_one_iff.mpr (by norm_num)
  have hterm : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) c n‖
      ≤ ‖LSeries.term (1 : ℕ → ℂ) 2 n‖ := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hc, show (2 : ℂ).re = 2 by norm_num]
    split_ifs with h
    · exact le_rfl
    · simp only [Pi.one_apply, norm_one]
      have hμ : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by positivity
      exact div_le_div_of_nonneg_right hμ hpos
  have hnorm2 : Summable fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) 2 n‖ := hs2.norm
  have hnormμ : Summable fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) c n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hnorm2
  have hre : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) 2 n‖ = (LSeries.term (1 : ℕ → ℂ) 2 n).re := by
    intro n
    simp only [LSeries.term]
    split_ifs with h
    · simp
    · rw [Pi.one_apply, show ((n : ℂ) ^ (2 : ℂ)) = ((n ^ 2 : ℝ) : ℂ) by push_cast; norm_cast,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real, Complex.ofReal_re]
      exact Real.norm_of_nonneg (by positivity)
  calc ‖(riemannZeta c)⁻¹‖ = ‖∑' n, LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) c n‖ := by
        rw [hinv, LSeries]
    _ ≤ ∑' n, ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) c n‖ :=
        norm_tsum_le_tsum_norm hnormμ
    _ ≤ ∑' n, ‖LSeries.term (1 : ℕ → ℂ) 2 n‖ := hnormμ.tsum_le_tsum hterm hnorm2
    _ = (∑' n, LSeries.term (1 : ℕ → ℂ) 2 n).re := by
        rw [Complex.re_tsum hs2]
        exact tsum_congr hre
    _ = Real.pi ^ 2 / 6 := by
        rw [← LSeries, LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two,
          show ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]

/-- Polynomial growth of `1/ζ` under RH, on `1/2 + 2δ ≤ Re s ≤ 2`, `|Im s| ≥ 2`:
`|1/ζ(s)| ≤ (π²/6) · ((2π²/3)(|Im s| + 4))^{(3-4δ)/δ}`. -/
theorem inv_riemannZeta_polynomial_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) (s : ℂ) (hs1 : 1 / 2 + 2 * δ ≤ s.re) (hs2 : s.re ≤ 2) (hst : 2 ≤ |s.im|) :
    ‖(riemannZeta s)⁻¹‖ ≤ (Real.pi ^ 2 / 6) *
      ((2 * Real.pi ^ 2 / 3) * (|s.im| + 4)) ^ ((3 - 4 * δ) / δ) := by
  set c : ℂ := ⟨2, s.im⟩ with hc
  have hcre : c.re = 2 := rfl
  have hcim : c.im = s.im := rfl
  set R : ℝ := 3 / 2 - δ with hR
  set r : ℝ := 3 / 2 - 2 * δ with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hrR : r < R := by rw [hr, hR]; linarith
  have hRpos : 0 < R := hr0.trans_lt hrR
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  -- geometry of the disk
  have hball : ∀ z ∈ ball c R,
      1 / 2 + δ < z.re ∧ z ≠ 1 ∧ |s.im| / 4 ≤ |z.im| ∧ ‖z‖ ≤ |s.im| + 4 := by
    intro z hz
    have hd : ‖z - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hz
    have hre := abs_re_le_norm (z - c)
    have him := abs_im_le_norm (z - c)
    rw [sub_re, hcre] at hre
    rw [sub_im, hcim] at him
    have h1 : 1 / 2 + δ < z.re := by
      have := neg_abs_le (z.re - 2)
      rw [hR] at hd
      linarith
    have h3 : |s.im| / 4 ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub s.im z.im
      rw [abs_sub_comm] at this
      rw [hR] at hd
      linarith
    have h2 : z ≠ 1 := by
      intro h
      rw [h, one_im, abs_zero] at h3
      linarith
    have h4 : ‖z‖ ≤ |s.im| + 4 := by
      have hzc : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
        calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
          _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
      have hcn : ‖c‖ ≤ 2 + |s.im| := by
        have := Complex.norm_le_abs_re_add_abs_im c
        rw [hcre, hcim] at this
        simpa using this
      rw [hR] at hd
      linarith
    exact ⟨h1, h2, h3, h4⟩
  have hdiff : DifferentiableOn ℂ riemannZeta (ball c R) := fun z hz =>
    (differentiableAt_riemannZeta (hball z hz).2.1).differentiableWithinAt
  have hne : ∀ z ∈ ball c R, riemannZeta z ≠ 0 := fun z hz =>
    riemannZeta_ne_zero_of_rh hRH (by linarith [(hball z hz).1]) (hball z hz).2.1
  obtain ⟨L, hL, hexp⟩ := exists_log_of_ball hdiff hne
  -- bound of ζ on the disk
  have hζc : 6 / Real.pi ^ 2 ≤ ‖riemannZeta c‖ := by
    have h := norm_inv_riemannZeta_le_of_re_two hcre
    have hζ0 : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hcre]; norm_num)
    rw [norm_inv] at h
    have hpos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr hζ0
    rw [inv_le_comm₀ hpos (by positivity)] at h
    simpa [one_div] using h
  have hζcpos : 0 < ‖riemannZeta c‖ := lt_of_lt_of_le (by positivity) hζc
  set K : ℝ := (2 * Real.pi ^ 2 / 3) * (|s.im| + 4) with hK
  have hK1 : 1 < K := by
    rw [hK]
    nlinarith [hpi, abs_nonneg s.im]
  have hKpos : 0 < K := by linarith
  set M : ℝ := Real.log K with hM
  have hMpos : 0 < M := Real.log_pos hK1
  have hbound : ∀ z ∈ ball c R, ‖riemannZeta z‖ ≤ ‖riemannZeta c‖ * Real.exp M := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hball z hz
    have hzre : 0 < z.re := by linarith
    have hz1 : ‖z - 1‖ ≥ |s.im| / 4 := by
      have := abs_im_le_norm (z - 1)
      rw [sub_im, one_im, sub_zero] at this
      linarith
    have hs4 : 0 < |s.im| / 4 := by linarith
    have hb := norm_riemannZeta_le hzre h2
    have hb1 : 1 / ‖z - 1‖ ≤ 2 := by
      calc 1 / ‖z - 1‖ ≤ 1 / (|s.im| / 4) := by gcongr
        _ = 4 / |s.im| := by field_simp
        _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hb2 : 1 / z.re ≤ 2 := by
      rw [div_le_iff₀ hzre]; linarith
    have hζz : ‖riemannZeta z‖ ≤ 4 * (|s.im| + 4) := by
      calc ‖riemannZeta z‖ ≤ ‖z‖ * (1 / ‖z - 1‖ + 1 / z.re) := hb
        _ ≤ (|s.im| + 4) * (2 + 2) := by gcongr
        _ = 4 * (|s.im| + 4) := by ring
    rw [hM, Real.exp_log hKpos, hK]
    calc ‖riemannZeta z‖ ≤ 4 * (|s.im| + 4) := hζz
      _ = (6 / Real.pi ^ 2) * ((2 * Real.pi ^ 2 / 3) * (|s.im| + 4)) := by
          field_simp
          ring
      _ ≤ ‖riemannZeta c‖ * ((2 * Real.pi ^ 2 / 3) * (|s.im| + 4)) := by
          gcongr
  have hsmem : s ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    have := Complex.norm_le_abs_re_add_abs_im (s - c)
    rw [sub_re, sub_im, hcre, hcim, sub_self, abs_zero, add_zero] at this
    rw [hr]
    calc ‖s - c‖ ≤ |s.re - 2| := this
      _ = 2 - s.re := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      _ ≤ 3 / 2 - 2 * δ := by linarith
  have hBC := norm_inv_le_of_log hr0 hrR hL hexp hMpos hbound hsmem
  refine hBC.trans ?_
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hA : 2 * M * r / (R - r) = M * ((3 - 4 * δ) / δ) := by
    rw [hr, hR, show (3 / 2 - δ - (3 / 2 - 2 * δ) : ℝ) = δ by ring]
    field_simp
    ring
  rw [hA, Real.exp_mul, hM, Real.exp_log hKpos]
  gcongr
  exact norm_inv_riemannZeta_le_of_re_two hcre

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.inv_riemannZeta_polynomial_bound
#print axioms CompactDualSpectrum.exists_log_of_ball
#print axioms CompactDualSpectrum.norm_inv_le_of_log
#print axioms CompactDualSpectrum.riemannZeta_ne_zero_of_rh
#print axioms CompactDualSpectrum.norm_inv_riemannZeta_le_of_re_two
