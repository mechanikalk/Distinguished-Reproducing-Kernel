import FloorIteration

/-! A symmetric four-point model for testing the reverse of the finite-scale
estimate. The parameters are explicitly constructed complex numbers. -/
noncomputable section
namespace CompactDualHeight.FloorQuartet

open CompactDualSpectrum.FloorIteration

/-- Conjugation negates the second sign. Reflection around one half
negates both signs. -/
def point (γ : ℝ) (i : Bool × Bool) : ℂ :=
  ⟨if i.1 then 3 / 4 else 1 / 4, if i.2 then γ else -γ⟩

theorem quartet_symmetries (γ : ℝ) (i : Bool × Bool) :
    star (point γ i) = point γ (i.1, !i.2) ∧
      1 - point γ i = point γ (!i.1, !i.2) := by
  rcases i with ⟨p, q⟩
  cases p <;> cases q <;> constructor <;> apply Complex.ext <;> norm_num [point]

/-- All toy spectral parameters through height H lie on the critical line. -/
def onLineThrough (γ H : ℝ) : Prop :=
  ∀ i : Bool × Bool, |(point γ i).im| ≤ H → (point γ i).re = 1 / 2

private theorem height_point (γ : ℝ) (i : Bool × Bool) :
    |(point γ i).im| = |γ| := by
  rcases i with ⟨p, q⟩
  cases q <;> simp [point]

private theorem strip_point (γ : ℝ) (i : Bool × Bool) :
    0 < (point γ i).re ∧ (point γ i).re < 1 := by
  rcases i with ⟨p, q⟩
  cases p <;> norm_num [point]

/-- Coefficient from the signed dyadic Gaussian prime-power explicit formula. -/
def coefficient (ρ : ℂ) : ℂ :=
  -((2 : ℂ) - (2 : ℂ) ^ ρ) * boxResponse (ρ - 1/2) ^ 2

theorem coefficient_mul_cpow_eq_zeroTerm (ρ : ℂ) (x : ℝ) :
    coefficient ρ * (x:ℂ)^ρ = zeroTerm ρ x := by
  rw [coefficient, zeroTerm, neg_sub]

def packetSum (γ x : ℝ) : ℂ :=
  ∑ i : Bool × Bool, coefficient (point γ i) * (x : ℂ) ^ point γ i

private theorem norm_two_cpow (ρ : ℂ) : ‖(2 : ℂ) ^ ρ‖ = (2 : ℝ) ^ ρ.re := by
  simpa only [Complex.ofReal_ofNat] using
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) ρ

theorem coefficient_ne_zero (ρ : ℂ) (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) :
    coefficient ρ ≠ 0 := by
  have hnorm : ‖(2 : ℂ) ^ ρ‖ < 2 := by
    rw [norm_two_cpow]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h₁
  have hmul : (2 : ℂ) ≠ (2 : ℂ) ^ ρ := by
    rintro h
    rw [← h] at hnorm
    norm_num at hnorm
  have hstrip : |(ρ - 1/2).re| ≤ 1/2 := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hmul))
    (pow_ne_zero _ (boxResponse_ne_zero _ hstrip))

private theorem term_bound (n : ℕ) {ρ : ℂ} {x : ℝ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1)
    (hγ : height n ≤ |ρ.im|) (hx : 1 ≤ x) (hmax : x ≤ reach n) :
    ‖coefficient ρ * (x : ℂ) ^ ρ‖ ≤ (1/32) * Real.sqrt x := by
  have hs : |(ρ - 1/2).re| ≤ 1/2 := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hi : |(ρ - 1/2).im| = |ρ.im| := by norm_num
  have hb := stage_packet_bound n (ρ-1/2) hs (hi ▸ hγ)
  rw [hi] at hb
  have hsixteen : (16:ℝ) ≤ |ρ.im| := by
    refine le_trans ?_ hγ
    unfold height
    calc
      (16:ℝ) = 2^4 := by norm_num
      _ ≤ (2:ℝ)^(24+n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hg2 : 128 ≤ |ρ.im|^2 := by nlinarith
  have hp : (0:ℝ) < 2^bits n := by positivity
  have hbox : ‖boxResponse (ρ-1/2)‖^2 ≤ (1/128) / (2:ℝ)^bits n := by
    calc
      _ ≤ 1 / ((2:ℝ)^bits n * |ρ.im|^2) := hb
      _ ≤ 1 / ((2:ℝ)^bits n * 128) := one_div_le_one_div_of_le (by positivity) (by gcongr)
      _ = (1/128) / (2:ℝ)^bits n := by rw [mul_comm, ← div_div]
  have hroot : Real.sqrt x ≤ (2 : ℝ)^bits n := by
    apply (Real.sqrt_le_left hp.le).mpr
    simpa only [reach, ← pow_mul, Nat.mul_comm (bits n) 2] using hmax
  have hxratio : x / (2:ℝ)^bits n ≤ Real.sqrt x := by
    apply (div_le_iff₀ hp).mpr
    calc
      x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt (by linarith)).symm
      _ ≤ Real.sqrt x * (2:ℝ)^bits n := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
  have htwo : ‖(2:ℂ) ^ ρ‖ ≤ 2 := by
    rw [norm_two_cpow]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h₁.le
  have hmult : ‖(2:ℂ) - (2:ℂ) ^ ρ‖ ≤ 4 := by
    calc
      _ ≤ ‖(2:ℂ)‖ + ‖(2:ℂ)^ρ‖ := norm_sub_le _ _
      _ ≤ 4 := by norm_num; linarith
  have hpow : ‖(x:ℂ)^ρ‖ ≤ x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simpa using Real.rpow_le_rpow_of_exponent_le hx h₁.le
  rw [coefficient, norm_mul, norm_mul, norm_neg, norm_pow]
  calc
    _ ≤ 4 * ((1/128) / (2:ℝ)^bits n) * x := by gcongr
    _ = (1/32) * (x / (2:ℝ)^bits n) := by ring
    _ ≤ (1/32) * Real.sqrt x := by gcongr

/-- Even the absolute sum of the four actual packet contributions stays
within a stronger bound than the certified prime-sum window of this stage. -/
theorem stage_packetSum_eighth (n : ℕ) {γ x : ℝ} (hγ : height n ≤ γ)
    (hx : 1 ≤ x) (hmax : x ≤ reach n) : ‖packetSum γ x‖ ≤ (1/8) * Real.sqrt x := by
  calc
    _ ≤ ∑ i : Bool × Bool, ‖coefficient (point γ i) * (x:ℂ)^point γ i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Bool × Bool, (1/32) * Real.sqrt x := by
      apply Finset.sum_le_sum
      intro i _
      apply term_bound n (strip_point γ i).1 (strip_point γ i).2 _ hx hmax
      rw [height_point, abs_of_nonneg (le_trans (show 0 ≤ height n by unfold height; positivity) hγ)]
      exact hγ
    _ = (1/8) * Real.sqrt x := by simp; ring

theorem stage_packetSum_bound (n : ℕ) {γ x : ℝ} (hγ : height n ≤ γ)
    (hx : 1 ≤ x) (hmax : x ≤ reach n) : ‖packetSum γ x‖ ≤ 16 * Real.sqrt x :=
  (stage_packetSum_eighth n hγ hx hmax).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

/-- For every proposed higher ordinate, the same hypotheses on the model
spectrum at the old height and the same finite signed-sum estimate coexist
with an off-line point below the proposed height. -/
theorem no_model_floor_raise_at_stage (n : ℕ) {H : ℝ} (hH : height n < H) :
    ∃ γ : ℝ, height n < γ ∧ γ < H ∧ onLineThrough γ (height n) ∧
      (∀ x : ℝ, 4 ≤ x → x ≤ reach n → ‖packetSum γ x‖ ≤ 16 * Real.sqrt x) ∧
      (∀ i : Bool × Bool, coefficient (point γ i) ≠ 0) ∧ ¬ onLineThrough γ H := by
  obtain ⟨γ, hlow, hhigh⟩ := exists_between hH
  have hg : 0 ≤ γ := le_trans (show 0 ≤ height n by unfold height; positivity) hlow.le
  refine ⟨γ, hlow, hhigh, ?_, fun x hx hmax ↦ stage_packetSum_bound n hlow.le (by linarith) hmax,
    fun i ↦ coefficient_ne_zero _ (strip_point γ i).1 (strip_point γ i).2, ?_⟩
  · intro i hi
    rw [height_point, abs_of_nonneg hg] at hi
    exact False.elim (hlow.not_ge hi)
  · intro h
    have habs : |(point γ (true, true)).im| ≤ H := by
      simpa [height_point, abs_of_nonneg hg] using hhigh.le
    have hbad := h (true, true) habs
    norm_num [point] at hbad

theorem no_model_floor_raise {H : ℝ} (hH : (2:ℝ)^24 < H) :
    ∃ γ : ℝ, (2:ℝ)^24 < γ ∧ γ < H ∧ onLineThrough γ ((2:ℝ)^24) ∧
      (∀ x : ℝ, 4 ≤ x → x ≤ (2:ℝ)^1424 → ‖packetSum γ x‖ ≤ 16 * Real.sqrt x) ∧
      (∀ i : Bool × Bool, coefficient (point γ i) ≠ 0) ∧ ¬ onLineThrough γ H :=
  no_model_floor_raise_at_stage 0 hH

open scoped ComplexConjugate

private theorem tilted_conj (h : ℝ) (q : ℂ) : tilted h (conj q) = conj (tilted h q) := by
  unfold tilted
  simp only [map_div₀, map_mul, Complex.conj_ofReal, ←Complex.sinh_conj]

private theorem response_conj (z : ℂ) (hs : |z.re| ≤ 1/2) :
    boxResponse (conj z) = conj (boxResponse z) := by
  unfold boxResponse
  rw [(multipliable_pairedBox z hs).map_tprod conj Complex.continuous_conj]
  apply tprod_congr
  intro i
  simp only [pairedBox, map_mul, ← tilted_conj, map_add, map_one, map_sub]

private theorem cpow_conj_pos {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    (x:ℂ) ^ (conj ρ) = conj ((x:ℂ)^ρ) := by
  rw [Complex.cpow_conj _ _ (by simp [Complex.arg_ofReal_of_nonneg hx.le, Real.pi_ne_zero.symm]),
    Complex.conj_ofReal]

private theorem coefficient_conj (ρ : ℂ) (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) :
    coefficient (conj ρ) = conj (coefficient ρ) := by
  have hs : |(ρ-1/2).re| ≤ 1/2 := by rw [abs_le]; norm_num; constructor <;> linarith
  have hc : conj ρ - 1/2 = conj (ρ-1/2) := by rw [map_sub, map_div₀, map_one, map_ofNat]
  have h2 := cpow_conj_pos (by norm_num : (0:ℝ)<2) ρ
  simp only [Complex.ofReal_ofNat] at h2
  unfold coefficient
  rw [hc, response_conj _ hs, h2]
  simp only [map_mul, map_neg, map_sub, map_ofNat, map_pow]

private theorem negative_height_term (γ x : ℝ) (hx : 0 < x) (p : Bool) :
    coefficient (point γ (p,false)) * (x:ℂ)^point γ (p,false) =
    conj (coefficient (point γ (p,true)) * (x:ℂ)^point γ (p,true)) := by
  have hpt : point γ (p,false) = conj (point γ (p,true)) := by
    exact (quartet_symmetries γ (p,true)).1.symm
  rw [hpt, coefficient_conj _ (strip_point γ (p,true)).1 (strip_point γ (p,true)).2,
    cpow_conj_pos hx, map_mul]

private theorem packetSum_re_eq (γ x : ℝ) (hx : 0 < x) :
    (packetSum γ x).re =
      2*(coefficient (point γ (false,true)) * (x:ℂ)^point γ (false,true)).re +
      2*(coefficient (point γ (true,true)) * (x:ℂ)^point γ (true,true)).re := by
  simp only [packetSum, Fintype.sum_prod_type, Fintype.sum_bool, negative_height_term γ x hx,
    Complex.add_re, Complex.conj_re]
  ring

/-- The model sum is real on the positive x-axis. -/
theorem packetSum_im (γ x : ℝ) (hx : 0 < x) : (packetSum γ x).im = 0 := by
  simp only [packetSum, Fintype.sum_prod_type, Fintype.sum_bool, negative_height_term γ x hx,
    Complex.add_im, Complex.conj_im]
  ring

private theorem power_exp (s γ t : ℝ) :
    ((Real.exp t : ℝ) : ℂ)^(⟨s,γ⟩ : ℂ) =
      (Real.exp (t*s) : ℝ) * Complex.exp (↑(t*γ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

private theorem select_phase {c : ℂ} {γ : ℝ} (hγ : 0 < γ) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ c * Complex.exp (↑(t*γ) * Complex.I) = (‖c‖ : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((T*γ + c.arg)/(2*Real.pi))
  have hpi : 0 < 2*Real.pi := by positivity
  have hng := (div_le_iff₀ hpi).mp hn
  let t : ℝ := (n*(2*Real.pi)-c.arg)/γ
  refine ⟨t,(le_div_iff₀ hγ).mpr (by linarith),?_⟩
  have htg : t*γ = n*(2*Real.pi) - c.arg := div_mul_cancel₀ _ hγ.ne'
  rw [htg]
  push_cast
  rw [sub_mul, Complex.exp_sub, show ((n:ℂ)*(2*Real.pi)*Complex.I) =
      (n:ℂ)*(2*Real.pi*Complex.I) by ring, Complex.exp_nat_mul_two_pi_mul_I]
  rw [mul_one_div, div_eq_iff (Complex.exp_ne_zero _)]
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

/-- Phase alignment gives arbitrarily large positive excursions of this
same signed quartet beyond the finite window. The exponent 5/8 is strictly
between the critical exponent and the real part of its right-hand pair. -/
theorem packetSum_exceeds_five_eighths (γ : ℝ) (hγ : 0 < γ) (C X : ℝ) :
    ∃ x : ℝ, X < x ∧ C * x^(5/8 : ℝ) < (packetSum γ x).re := by
  let c := coefficient (point γ (true,true))
  let b := ‖coefficient (point γ (false,true))‖
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr
    (coefficient_ne_zero _ (strip_point γ (true,true)).1 (strip_point γ (true,true)).2)
  have hb : 0 ≤ b := norm_nonneg _
  let k := (|C|+2*b+1)/(2*‖c‖)
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨t, ht, halign⟩ := select_phase (c := c) hγ (max |X| (8*k))
  have htX := (le_max_left |X| (8*k)).trans ht
  have htk := (le_max_right |X| (8*k)).trans ht
  let E := Real.exp (t/8)
  have ht' : 0 ≤ t := (abs_nonneg _).trans htX
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  have hEk : k < E := by
    have h := Real.add_one_le_exp (t/8)
    dsimp [E]; linarith
  have hCE : C + 2*b < 2*‖c‖*E := by
    have hl := (div_lt_iff₀ (by positivity : 0 < 2*‖c‖)).mp hEk
    linarith [le_abs_self C]
  have hQ : Real.exp (t*(1/4)) = E^2 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hR : Real.exp (t*(3/4)) = E^6 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hX : Real.exp t ^(5/8 : ℝ) = E^5 := by
    dsimp [E]; rw [← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  let x := Real.exp t
  have hx : 0 < x := Real.exp_pos _
  have hr : (coefficient (point γ (true,true)) * (x:ℂ)^point γ (true,true)).re =
      ‖c‖ * E^6 := by
    change (c * (((Real.exp t : ℝ):ℂ) ^ (⟨3/4,γ⟩ : ℂ))).re = _
    rw [power_exp, mul_left_comm, halign, ← Complex.ofReal_mul, Complex.ofReal_re, hR, mul_comm]
  have hl : -(b*E^2) ≤
      (coefficient (point γ (false,true)) * (x:ℂ)^point γ (false,true)).re := by
    apply le_trans _ (abs_le.mp (Complex.abs_re_le_norm _)).1
    apply neg_le_neg
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    change b * Real.exp t ^ (1/4 : ℝ) ≤ b * E^2
    rw [← Real.exp_mul, hQ]
  refine ⟨x, lt_of_le_of_lt (le_abs_self X |>.trans htX) ?_, ?_⟩
  · dsimp [x]; linarith [Real.add_one_le_exp t]
  · rw [packetSum_re_eq _ _ hx, hr]
    change C * Real.exp t ^ (5/8:ℝ) < _
    rw [hX]
    have hpow : E^2 ≤ E^5 := pow_le_pow_right₀ hE (by decide)
    have hbl := mul_le_mul_of_nonneg_left hpow hb
    have hfinal := mul_lt_mul_of_pos_right hCE (by positivity : 0 < E^5)
    nlinarith only [hl, hbl, hfinal]

/-- A single real signed model works for any proposed advance in height.
It meets the complete old window and violates an all-scale upper bound on
the very same sum, at arbitrarily large x, even with exponent 5/8. -/
theorem stage_floor_and_signed_sum_do_not_raise_height (n : ℕ) {H : ℝ} (hH : height n < H) :
    ∃ γ : ℝ, height n < γ ∧ γ < H ∧ onLineThrough γ (height n) ∧
      ¬ onLineThrough γ H ∧
      (∀ x : ℝ, 4 ≤ x → x ≤ reach n → |(packetSum γ x).re| ≤ 16 * Real.sqrt x) ∧
      (∀ C X : ℝ, ∃ x : ℝ, X < x ∧ C * x^(5/8 : ℝ) < (packetSum γ x).re) := by
  obtain ⟨γ,hlo,hhi,hfloor,hbound,_,hfail⟩ := no_model_floor_raise_at_stage n hH
  refine ⟨γ,hlo,hhi,hfloor,hfail,?_,packetSum_exceeds_five_eighths _ (lt_trans (show 0 < height n by unfold height; positivity) hlo)⟩
  intro x hx hmax
  exact (Complex.abs_re_le_norm _).trans (hbound x hx hmax)

theorem finite_floor_and_signed_sum_do_not_raise_height {H : ℝ} (hH : (2:ℝ)^24 < H) :
    ∃ γ : ℝ, (2:ℝ)^24 < γ ∧ γ < H ∧ onLineThrough γ ((2:ℝ)^24) ∧
      ¬ onLineThrough γ H ∧
      (∀ x : ℝ, 4 ≤ x → x ≤ (2:ℝ)^1424 → |(packetSum γ x).re| ≤ 16 * Real.sqrt x) ∧
      (∀ C X : ℝ, ∃ x : ℝ, X < x ∧ C * x^(5/8 : ℝ) < (packetSum γ x).re) :=
  stage_floor_and_signed_sum_do_not_raise_height 0 hH

/-- Critical-line contributions with any fixed square-root bound persist
in the model. They cannot remove its large positive excursions. -/
theorem adding_bounded_background (f : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, 4 ≤ x → |f x| ≤ B * Real.sqrt x) {γ : ℝ} (hγ : 0 < γ)
    (C X : ℝ) : ∃ x : ℝ, X < x ∧
      C * x^(5/8 : ℝ) < f x + (packetSum γ x).re := by
  obtain ⟨x,hx,H⟩ := packetSum_exceeds_five_eighths γ hγ (C+B) (max X 4)
  have h4 := (le_max_right X 4).trans hx.le
  have hpow : Real.sqrt x ≤ x^(5/8 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1 := (abs_le.mp (hf x h4)).1
  have h2 := mul_le_mul_of_nonneg_left hpow hB
  exact ⟨x, (le_max_left X 4).trans_lt hx, by linarith⟩

private theorem gamma_error_cap {x : ℝ} (hx : 4 ≤ x) :
    15/x ≤ (15/8) * Real.sqrt x := by
  have hs : 2 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  calc
    15/x ≤ 15/(4:ℝ) := by gcongr
    _ = (15/8:ℝ)*2 := by norm_num
    _ ≤ (15/8)*Real.sqrt x := by gcongr

/-- Keep any real low-height contribution satisfying the project's norm
budget and its full Gamma error. At every stage, the original 10282
bound still holds after inserting the symmetric quartet, while the total
has arbitrarily large positive excursions relative to x^(5/8). -/
theorem floor_obstruction_with_background (n : ℕ) {H : ℝ} (hH : height n < H)
    (L E : ℝ → ℝ) (hL : ∀ x, 4 ≤ x → |L x| ≤ 10280 * Real.sqrt x)
    (hE : ∀ x, 4 ≤ x → |E x| ≤ 15/x) :
    ∃ γ : ℝ, height n < γ ∧ γ < H ∧ onLineThrough γ (height n) ∧
      ¬ onLineThrough γ H ∧
      (∀ x : ℝ, 4 ≤ x → x ≤ reach n →
        |(L x + E x) + (packetSum γ x).re| ≤ 10282 * Real.sqrt x) ∧
      (∀ C X : ℝ, ∃ x : ℝ, X < x ∧
        C * x^(5/8 : ℝ) < (L x + E x) + (packetSum γ x).re) := by
  obtain ⟨γ,hl,hh,hfloor,_,_,hfail⟩ := no_model_floor_raise_at_stage n hH
  have hbackground (x : ℝ) (hx : 4 ≤ x) :
      |L x + E x| ≤ (10280 + 15/8) * Real.sqrt x := by
    calc
      _ ≤ |L x| + |E x| := abs_add_le _ _
      _ ≤ 10280 * Real.sqrt x + (15/8)*Real.sqrt x :=
        add_le_add (hL x hx) ((hE x hx).trans (gamma_error_cap hx))
      _ = _ := (add_mul _ _ _).symm
  refine ⟨γ,hl,hh,hfloor,hfail,?_,adding_bounded_background _
    (by norm_num : (0:ℝ) ≤ 10280+15/8) hbackground
    (lt_trans (show 0 < height n by unfold height; positivity) hl)⟩
  intro x hx hr
  calc
    _ ≤ |L x + E x| + |(packetSum γ x).re| := abs_add_le _ _
    _ ≤ (10280 + 15/8)*Real.sqrt x + (1/8)*Real.sqrt x :=
      add_le_add (hbackground x hx) ((Complex.abs_re_le_norm _).trans
        (stage_packetSum_eighth n hl.le (by linarith) hr))
    _ = _ := by ring

end CompactDualHeight.FloorQuartet

#print axioms CompactDualHeight.FloorQuartet.quartet_symmetries
#print axioms CompactDualHeight.FloorQuartet.no_model_floor_raise

#print axioms CompactDualHeight.FloorQuartet.packetSum_im
#print axioms CompactDualHeight.FloorQuartet.finite_floor_and_signed_sum_do_not_raise_height

#print axioms CompactDualHeight.FloorQuartet.stage_floor_and_signed_sum_do_not_raise_height

#print axioms CompactDualHeight.FloorQuartet.adding_bounded_background

#print axioms CompactDualHeight.FloorQuartet.floor_obstruction_with_background
