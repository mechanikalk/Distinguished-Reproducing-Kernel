import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

namespace CompactDualHeight
open scoped BigOperators

/-- One normalized hyperbolic-sine factor from a tilted box of half-width `h`. -/
noncomputable def tilted (h : ℝ) (q : ℂ) : ℂ :=
  Complex.sinh ((h : ℂ) * q) / (q * (Real.sinh h : ℂ))

private theorem norm_sinh_le_three_halves {w : ℂ} (h₀ : 0 ≤ w.re) (h₁ : w.re ≤ 1 / 2) :
    ‖Complex.sinh w‖ ≤ 3 / 2 := by
  have he : Real.exp (1 / 2) ≤ 2 := by
    rw [Real.exp_half]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith [Real.exp_one_lt_three]⟩
  have hp := (Real.exp_le_exp.mpr h₁).trans he
  have hm : Real.exp (-w.re) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr h₀)
  rw [Complex.sinh, norm_div]
  norm_num only [Complex.norm_ofNat]
  have ht := norm_sub_le (Complex.exp w) (Complex.exp (-w))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at ht
  linarith

theorem norm_tilted_le {h : ℝ} {q : ℂ} (hh : 0 < h) (hh' : h ≤ 1 / 4)
    (hq₀ : 0 ≤ q.re) (hq₁ : q.re ≤ 2) (hγ : 0 < |q.im|) :
    ‖tilted h q‖ ≤ (3 / 2) / (h * |q.im|) := by
  have hr : ((h : ℂ) * q).re = h * q.re := by simp [Complex.mul_re]
  have hw : ‖Complex.sinh ((h : ℂ) * q)‖ ≤ 3 / 2 := by
    apply norm_sinh_le_three_halves
    · rw [hr]
      positivity
    · rw [hr]
      calc h * q.re ≤ (1 / 4 : ℝ) * 2 := mul_le_mul hh' hq₁ hq₀ (by norm_num)
           _ = 1 / 2 := by norm_num
  have hs := Real.self_le_sinh_iff.mpr hh.le
  have hd : h * |q.im| ≤ ‖q‖ * Real.sinh h := by
    rw [mul_comm]
    exact mul_le_mul (Complex.abs_im_le_norm q) hs hh.le (norm_nonneg _)
  rw [tilted, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hh.le.trans hs)]
  exact div_le_div₀ (by norm_num) hw (mul_pos hh hγ) hd

/-- Zero-based index, so the first half-width is 1/16. -/
noncomputable def boxWidth (i : ℕ) : ℝ := 1 / (2 : ℝ) ^ (i + 4)

noncomputable def pairedBox (i : ℕ) (z : ℂ) : ℂ :=
  tilted (boxWidth i) (1 + z) * tilted (boxWidth i) (1 - z)

noncomputable def boxProduct (k : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.range k, pairedBox i z

private theorem width_pos (i : ℕ) : 0 < boxWidth i := by unfold boxWidth; positivity

private theorem width_le (i : ℕ) : boxWidth i ≤ 1 / 4 := by
  unfold boxWidth
  gcongr
  rw [pow_add]
  nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := i)]

private theorem tilted_pair_sq_le (i : ℕ) (z : ℂ) (hσ : |z.re| ≤ 1 / 2) (hγ : 0 < |z.im|) :
    ‖pairedBox i z‖ ^ 2 ≤ ((2 : ℝ) ^ (i + 5) * ((3 / 4) / |z.im|)) ^ 4 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hσ
  have hp := norm_tilted_le (q := 1 + z) (width_pos i) (width_le i)
    (by simp only [Complex.add_re, Complex.one_re]; linarith)
    (by simp only [Complex.add_re, Complex.one_re]; linarith) (by simpa using hγ)
  have hm := norm_tilted_le (q := 1 - z) (width_pos i) (width_le i)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith) (by simpa using hγ)
  simp at hp hm
  have hscale : (3 / 2) / (boxWidth i * |z.im|) =
      (2 : ℝ) ^ (i + 5) * ((3 / 4) / |z.im|) := by
    unfold boxWidth
    rw [show i + 5 = i + 4 + 1 by omega, pow_succ]
    field_simp
    ring
  rw [hscale] at hp hm
  rw [pairedBox, norm_mul]
  calc
    _ ≤ (((2 : ℝ) ^ (i + 5) * (3 / 4 / |z.im|)) *
          ((2 : ℝ) ^ (i + 5) * (3 / 4 / |z.im|))) ^ 2 := by gcongr
    _ = _ := by ring

/-- A pointwise estimate at complex frequency, retaining the slack from the sinh bound. -/
theorem boxProduct_sq_le (k : ℕ) (z : ℂ) (hσ : |z.re| ≤ 1 / 2) (hγ : 0 < |z.im|) :
    ‖boxProduct k z‖ ^ 2 ≤
      (2 : ℝ) ^ (2 * k * (k + 1) + 16 * k) * (3 / 4 / |z.im|) ^ (4 * k) := by
  induction k with
  | zero => simp [boxProduct]
  | succ k ih =>
    rw [boxProduct, Finset.prod_range_succ, ← boxProduct, norm_mul, mul_pow]
    refine (mul_le_mul ih (tilted_pair_sq_le k z hσ hγ) (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow]
    rw [← pow_mul]
    have hpow : 2 * (k + 1) * (k + 1 + 1) + 16 * (k + 1) =
        (2 * k * (k + 1) + 16 * k) + (k + 5) * 4 := by ring
    have hdeg : 4 * (k + 1) = 4 * k + 4 := by ring
    rw [hpow, hdeg, pow_add, pow_add]
    ring

private theorem bound_at_height {e b m d : ℕ} {G : ℝ} (hd : 4 ≤ d)
    (hG : (2 : ℝ)^m ≤ G) (hexp : e + b = m * (d - 2)) :
    (2 : ℝ)^e * (3 / 4 / G)^d ≤ (1 / 2) / ((2 : ℝ)^b * G^2) := by
  have hpos : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hp : (2 : ℝ)^e * (2 : ℝ)^b * G^2 ≤ G^d := calc
    _ = ((2 : ℝ)^m)^(d - 2) * G^2 := by rw [← pow_add, hexp, pow_mul]
    _ ≤ G^(d - 2) * G^2 := by gcongr
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ d by omega)]
  have hq : (2 : ℝ)^e / G^d ≤ 1 / ((2 : ℝ)^b * G^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
    exact hp
  have hc : (3 / 4 : ℝ)^d ≤ 1 / 2 := calc
    _ ≤ (3 / 4 : ℝ)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    _ ≤ 1 / 2 := by norm_num
  rw [div_pow]
  calc
    _ = (3 / 4 : ℝ)^d * (2^e / G^d) := by ring
    _ ≤ (1 / 2) * (1 / ((2 : ℝ)^b * G^2)) := mul_le_mul hc hq (by positivity) (by norm_num)
    _ = _ := by ring

/-- The stronger factor `1/2` leaves room for a separately bounded tail. -/
theorem boxProduct_sq_le_at_height (k m b : ℕ) (z : ℂ) (hk : 1 ≤ k)
    (hσ : |z.re| ≤ 1 / 2) (hγ : (2 : ℝ)^m ≤ |z.im|)
    (hb : 2*k*(k+1) + 16*k + b = m * (4*k-2)) :
    ‖boxProduct k z‖^2 ≤ (1/2) / ((2 : ℝ)^b * |z.im|^2) := by
  exact (boxProduct_sq_le k z hσ (lt_of_lt_of_le (by positivity) hγ)).trans
    (bound_at_height (by omega) hγ hb)

theorem height_8192 (z : ℂ) (hσ : |z.re| ≤ 1 / 2) (hγ : 8192 ≤ |z.im|) :
    ‖boxProduct 8 z‖^2 ≤ (1/2) / ((2 : ℝ)^118 * |z.im|^2) := by
  exact boxProduct_sq_le_at_height 8 13 118 z (by decide) hσ (by norm_num; exact hγ) (by decide)

theorem height_two_pow_24 (z : ℂ) (hσ : |z.re| ≤ 1 / 2) (hγ : (2 : ℝ)^24 ≤ |z.im|) :
    ‖boxProduct 19 z‖^2 ≤ (1/2) / ((2 : ℝ)^712 * |z.im|^2) := by
  exact boxProduct_sq_le_at_height 19 24 712 z (by decide) hσ hγ (by decide)


open scoped Interval Topology
open Filter Asymptotics

private theorem norm_tilted_le_exp {h : ℝ} {q : ℂ} (hh : 0 < h) (hq₀ : 0 < q.re)
    (hq₁ : q.re ≤ 2) : ‖tilted h q‖ ≤ Real.exp (2*h) := by
  have hq : q ≠ 0 := by intro he; simp [he] at hq₀
  have hs := Real.self_le_sinh_iff.mpr hh.le
  have hsp : 0 < Real.sinh h := hh.trans_le hs
  have hi : (∫ x : ℝ in -h..h, Complex.exp (q * x)) =
      2 * Complex.sinh ((h : ℂ) * q) / q := by
    rw [integral_exp_mul_complex hq, Complex.sinh]
    simp only [Complex.ofReal_neg, mul_neg, mul_comm q (h : ℂ)]
    ring
  have hb : ‖∫ x : ℝ in -h..h, Complex.exp (q * x)‖ ≤ Real.exp (2*h) * (2*h) := by
    convert intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := h)
      (f := fun x : ℝ => Complex.exp (q * x)) (C := Real.exp (2*h)) ?_ using 1
    · rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
    · intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      rw [Complex.norm_exp, Complex.mul_re]; simp only [Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_left hx.2 hq₀.le).trans
        (mul_le_mul_of_nonneg_right hq₁ hh.le)
  rw [hi, norm_div, norm_mul, Complex.norm_ofNat] at hb
  have hqn := norm_pos_iff.mpr hq
  rw [div_le_iff₀ hqn] at hb
  rw [tilted, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp,
    div_le_iff₀ (mul_pos hqn hsp)]
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.exp_pos (2*h)).le hqn.le)]

private theorem boxWidth_succ (i : ℕ) : boxWidth (i+1) = boxWidth i / 2 := by
  unfold boxWidth
  rw [show i+1+4=i+4+1 by omega, pow_succ]
  ring

private theorem pairedBox_sq_le_exp (i : ℕ) (z : ℂ) (hσ : |z.re| ≤ 1/2) :
    ‖pairedBox i z‖^2 ≤ Real.exp (8 * boxWidth i) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hσ
  have hp := norm_tilted_le_exp (q := 1+z) (width_pos i)
    (by simp only [Complex.add_re, Complex.one_re]; linarith)
    (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hm := norm_tilted_le_exp (q := 1-z) (width_pos i)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  rw [pairedBox, norm_mul, sq]
  calc
    _ ≤ (Real.exp (2 * boxWidth i) * Real.exp (2 * boxWidth i)) *
      (Real.exp (2 * boxWidth i) * Real.exp (2 * boxWidth i)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem tail_sq_le (k n : ℕ) (z : ℂ) (hσ : |z.re| ≤ 1/2) :
    ‖∏ i ∈ Finset.range n, pairedBox (k+i) z‖^2 ≤
      Real.exp (16 * (boxWidth k - boxWidth (k+n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, norm_mul, mul_pow]
    calc
      _ ≤ Real.exp (16 * (boxWidth k - boxWidth (k + n))) *
          Real.exp (8 * boxWidth (k + n)) :=
        mul_le_mul ih (pairedBox_sq_le_exp (k+n) z hσ) (sq_nonneg _) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, ← Nat.add_assoc, boxWidth_succ]; congr 1; ring

private theorem width_le_first_tail {k : ℕ} (hk : 1 ≤ k) : boxWidth k ≤ 1/32 := by
  unfold boxWidth
  gcongr
  calc (32 : ℝ) = 2^5 := by norm_num
       _ ≤ 2^(k+4) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem boxProduct_sq_le_after_height (k m b n : ℕ) (z : ℂ) (hk : 1 ≤ k)
    (hσ : |z.re| ≤ 1 / 2) (hγ : (2 : ℝ)^m ≤ |z.im|)
    (hb : 2*k*(k+1) + 16*k + b = m * (4*k-2)) :
    ‖boxProduct (k+n) z‖^2 ≤ 1 / ((2 : ℝ)^b * |z.im|^2) := by
  have hr := tail_sq_le k n z hσ
  have ht : Real.exp (16 * (boxWidth k - boxWidth (k+n))) ≤ 2 := by
    have he : Real.exp (1/2) ≤ 2 := by
      rw [Real.exp_half]
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num, by linarith [Real.exp_one_lt_three]⟩
    exact (Real.exp_le_exp.mpr (by linarith [width_le_first_tail hk, width_pos (k+n)])).trans he
  rw [boxProduct, Finset.prod_range_add, ← boxProduct, norm_mul, mul_pow]
  refine (mul_le_mul (boxProduct_sq_le_at_height k m b z hk hσ hγ hb) (hr.trans ht)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  ring


private noncomputable def sinhc : ℂ → ℂ := dslope Complex.sinh 0

private theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc, Complex.deriv_sinh]

private theorem sinhc_eq {w : ℂ} (hw : w ≠ 0) : sinhc w = Complex.sinh w / w := by
  simp [sinhc, dslope_of_ne _ hw, slope_def_field]

private theorem sinhc_diff : Differentiable ℂ sinhc := by
  exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_sinh.differentiableOn)

private theorem continuousTilt_eq (h : ℝ) (hh : 0 < h) (q : ℂ) (hq : q ≠ 0) :
    sinhc (↑h*q) / sinhc h = tilted h q := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [sinhc_eq (mul_ne_zero hc hq), sinhc_eq hc, tilted, Complex.ofReal_sinh]
  field_simp

private theorem summable_width : Summable boxWidth := by
  have h := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1 : ℝ)/2 < 1 by norm_num)).mul_right (1/16)
  convert h using 1
  ext i
  simp only [boxWidth, pow_add, one_div_pow]; ring

private theorem summable_tilted_sub_one (q : ℂ) (hq : q ≠ 0) :
    Summable (fun i => ‖tilted (boxWidth i) q - 1‖) := by
  let f : ℂ → ℂ := fun x => sinhc (x*q) / sinhc x
  have hf : DifferentiableAt ℂ f 0 := (sinhc_diff.differentiableAt.comp 0
    (differentiableAt_id.mul_const q)).div sinhc_diff.differentiableAt (by simp [sinhc_zero])
  have hf₀ : f 0 = 1 := by simp [f, sinhc_zero]
  have hO : (fun x => f x - 1) =O[𝓝 0] id := by
    simpa only [hf₀, sub_zero] using hf.hasDerivAt.isBigO_sub
  have hsum : Summable (fun i => ‖(boxWidth i : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (width_pos _)] using summable_width
  convert hO.comp_summable_norm hsum using 1
  ext i
  change ‖tilted (boxWidth i) q - 1‖ = ‖sinhc (↑(boxWidth i)*q) / sinhc ↑(boxWidth i) - 1‖
  rw [continuousTilt_eq _ (width_pos i) q hq]

private theorem multipliable_tilted (q : ℂ) (hq : q ≠ 0) :
    Multipliable fun i => tilted (boxWidth i) q := by
  simpa using multipliable_one_add_of_summable (summable_tilted_sub_one q hq)

private theorem tilted_ne_zero {h : ℝ} (hh : 0 < h) {q : ℂ} (hq : 0 < q.re) :
    tilted h q ≠ 0 := by
  have hq' : q ≠ 0 := by intro he; simp [he] at hq
  have hs : (Real.sinh h : ℂ) ≠ 0 := by
    exact_mod_cast (hh.trans_le (Real.self_le_sinh_iff.mpr hh.le)).ne'
  apply div_ne_zero _ (mul_ne_zero hq' hs)
  intro he
  rw [Complex.sinh, div_eq_zero_iff] at he
  rcases he with he | he
  · have hn := congrArg norm (sub_eq_zero.mp he)
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, Complex.neg_re,
      Complex.mul_re] at hn
    simp at hn
    nlinarith [mul_pos hh hq]
  · norm_num at he

private theorem tprod_tilted_ne_zero (q : ℂ) (hq : 0 < q.re) :
    ∏' i, tilted (boxWidth i) q ≠ 0 := by
  have hq' : q ≠ 0 := by intro he; simp [he] at hq
  have h := tprod_one_add_ne_zero_of_summable (f := fun i => tilted (boxWidth i) q - 1)
    (fun i => by simpa using tilted_ne_zero (width_pos i) hq) (summable_tilted_sub_one q hq')
  simpa using h

theorem multipliable_pairedBox (z : ℂ) (hσ : |z.re| ≤ 1/2) :
    Multipliable (fun i => pairedBox i z) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hσ
  have hp : 1+z ≠ 0 := by intro h; apply_fun Complex.re at h; simp at h; linarith
  have hm : 1-z ≠ 0 := by intro h; apply_fun Complex.re at h; simp at h; linarith
  exact (multipliable_tilted _ hp).mul (multipliable_tilted _ hm)

/-- Infinite frequency response of the full normalized dyadic box kernel. -/
noncomputable def boxResponse (z : ℂ) : ℂ := ∏' i, pairedBox i z

/-- The box multiplier remains nonzero even where its decay estimate is very small. -/
theorem boxResponse_ne_zero (z : ℂ) (hσ : |z.re| ≤ 1/2) : boxResponse z ≠ 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hσ
  have hp : 0 < (1+z).re := by simp; linarith
  have hm : 0 < (1-z).re := by simp; linarith
  have hpn : 1+z ≠ 0 := by intro he; simp [he] at hp
  have hmn : 1-z ≠ 0 := by intro he; simp [he] at hm
  unfold boxResponse pairedBox
  rw [(multipliable_tilted _ hpn).tprod_mul (multipliable_tilted _ hmn)]
  exact mul_ne_zero (tprod_tilted_ne_zero _ hp) (tprod_tilted_ne_zero _ hm)

theorem boxResponse_sq_le_at_height (k m b : ℕ) (z : ℂ) (hk : 1 ≤ k)
    (hσ : |z.re| ≤ 1 / 2) (hγ : (2 : ℝ)^m ≤ |z.im|)
    (hb : 2*k*(k+1) + 16*k + b = m * (4*k-2)) :
    ‖boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^b * |z.im|^2) := by
  have hlim : Tendsto (fun n => ‖boxProduct n z‖^2) atTop (𝓝 (‖boxResponse z‖^2)) :=
    (multipliable_pairedBox z hσ).tendsto_prod_tprod_nat.norm.pow 2
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact boxProduct_sq_le_after_height k m b a z hk hσ hγ hb

theorem boxResponse_height_two_pow_24 (z : ℂ) (hσ : |z.re| ≤ 1/2) (hγ : (2 : ℝ)^24 ≤ |z.im|) :
    ‖boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^712 * |z.im|^2) := by
  exact boxResponse_sq_le_at_height 19 24 712 z (by decide) hσ hγ (by decide)

theorem boxResponse_height_8192 (z : ℂ) (hσ : |z.re| ≤ 1/2) (hγ : 8192 ≤ |z.im|) :
    ‖boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^118 * |z.im|^2) := by
  exact boxResponse_sq_le_at_height 8 13 118 z (by decide) hσ (by norm_num; exact hγ) (by decide)

/-- At an arbitrary height, retain the slack of the individual tilted factors
and a bound on the product of all pairs after the first `k`. -/
theorem boxResponse_sq_le_of_cutoff (k b : ℕ) {H C : ℝ} (hk : 1 ≤ k) (hH : 0 < H)
    (htail : Real.exp (16 * boxWidth k) ≤ C)
    (hbudget : (2 : ℝ)^(2*k*(k+1)+16*k) * (3/4 : ℝ)^(4*k) * C * 2^b ≤ H^(4*k-2))
    (z : ℂ) (hσ : |z.re| ≤ 1/2) (hγ : H ≤ |z.im|) :
    ‖boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^b * |z.im|^2) := by
  have hpos := hH.trans_le hγ
  have hcap := hbudget.trans (pow_le_pow_left₀ hH.le hγ (4*k-2))
  have hlim : Tendsto (fun n ↦ ‖boxProduct n z‖^2) atTop (𝓝 (‖boxResponse z‖^2)) :=
    (multipliable_pairedBox z hσ).tendsto_prod_tprod_nat.norm.pow 2
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht := (tail_sq_le k j z hσ).trans ((Real.exp_le_exp.mpr
    (show 16 * (boxWidth k - boxWidth (k+j)) ≤ 16 * boxWidth k by
      linarith [width_pos (k+j)])).trans htail)
  rw [boxProduct, Finset.prod_range_add, ← boxProduct, norm_mul, mul_pow]
  refine (mul_le_mul (boxProduct_sq_le k z hσ hpos) ht (sq_nonneg _) (by positivity)).trans ?_
  rw [div_pow]
  calc
    _ = ((2 : ℝ)^(2*k*(k+1)+16*k) * (3/4 : ℝ)^(4*k) * C) / |z.im|^(4*k) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        _ = ((2 : ℝ)^(2*k*(k+1)+16*k) * (3/4 : ℝ)^(4*k) * C * 2^b) * |z.im|^2 := by ring
        _ ≤ |z.im|^(4*k-2) * |z.im|^2 := mul_le_mul_of_nonneg_right hcap (sq_nonneg _)
        _ = |z.im|^(4*k) := by rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 4*k)]

/-- The published conductor-four height permits 790 suppression bits with
twenty tilted pairs. The estimate concerns the packet at every such ordinate. -/
theorem boxResponse_height_twenty_five_million (z : ℂ) (hσ : |z.re| ≤ 1/2)
    (hγ : 25000000 ≤ |z.im|) :
    ‖boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^790 * |z.im|^2) := by
  apply boxResponse_sq_le_of_cutoff 20 790 (C := 1001/1000) (by decide) (by norm_num)
    _ _ z hσ hγ
  · have hwidth : 16 * boxWidth 20 = 1/1048576 := by norm_num [boxWidth]
    rw [hwidth]
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  · set_option exponentiation.threshold 1200 in norm_num

/-- At a fixed height `H`, the response at `iH` gives an explicit ceiling
on the strength of any uniform strip estimate for this packet. -/
theorem boxResponse_fixed_height_ceiling {H : ℝ} (hH : 0 < H) {b : ℕ}
    (h : ∀ z : ℂ, |z.re| ≤ 1/2 → H ≤ |z.im| →
      ‖boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^b * |z.im|^2)) :
    (2 : ℝ)^b ≤ 1 / (H^2 * ‖boxResponse ⟨0, H⟩‖^2) := by
  have hs : |(⟨0, H⟩ : ℂ).re| ≤ 1/2 := by norm_num
  have hi : |(⟨0, H⟩ : ℂ).im| = H := abs_of_pos hH
  have hw := h ⟨0, H⟩ hs hi.ge
  rw [hi, le_div_iff₀ (by positivity)] at hw
  have hn := norm_pos_iff.mpr (boxResponse_ne_zero _ hs)
  rw [le_div_iff₀ (by positivity)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hw

/-- Beyond a finite number of bits every stronger bound fails at the same
fixed height, independently of the choice of a proof of packet decay. -/
theorem boxResponse_fixed_height_eventually_fails {H : ℝ} (hH : 0 < H) :
    ∃ B : ℕ, ∀ b ≥ B, ¬ ∀ z : ℂ, |z.re| ≤ 1/2 → H ≤ |z.im| →
      ‖boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^b * |z.im|^2) := by
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt
    (1 / (H^2 * ‖boxResponse ⟨0, H⟩‖^2)) (by norm_num : 1 < (2 : ℝ))
  refine ⟨B, ?_⟩
  intro b hb h
  exact (hB.trans_le (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hb)).not_ge
    (boxResponse_fixed_height_ceiling hH h)
end CompactDualHeight

#print axioms CompactDualHeight.multipliable_pairedBox
#print axioms CompactDualHeight.boxResponse_ne_zero
#print axioms CompactDualHeight.boxResponse_sq_le_at_height
#print axioms CompactDualHeight.boxResponse_height_two_pow_24
#print axioms CompactDualHeight.boxResponse_sq_le_of_cutoff
#print axioms CompactDualHeight.boxResponse_height_twenty_five_million
#print axioms CompactDualHeight.boxResponse_fixed_height_ceiling
#print axioms CompactDualHeight.boxResponse_fixed_height_eventually_fails
