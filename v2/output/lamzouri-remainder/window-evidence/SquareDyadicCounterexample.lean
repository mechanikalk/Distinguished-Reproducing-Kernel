import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

noncomputable section
open Filter Real
open scoped Topology

namespace CompactDualSpectrum.SquareDyadicCounterexample

/-- This elementary example tests a dyadic recursion independently of prime counts. -/
private def frequency := Real.pi / Real.log 2
private def wave (r : ℝ) := Real.sqrt r * Real.sin (frequency * Real.log r)

def error (r : ℝ) := -1 + wave r
def difference (r : ℝ) := 2 * error r - error (2*r)

private theorem frequency_pos : 0 < frequency := by
  unfold frequency
  positivity

private theorem frequency_log_two : frequency * Real.log 2 = Real.pi :=
  div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

private theorem wave_twice {r : ℝ} (hr : 0 < r) : wave (2*r) = -Real.sqrt 2 * wave r := by
  unfold wave
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.log_mul (by norm_num) hr.ne',
    mul_add,frequency_log_two,add_comm Real.pi,Real.sin_add_pi]
  ring

private theorem difference_eq {r : ℝ} (hr : 0 < r) :
    difference r = -1 + (2+Real.sqrt 2)*wave r := by
  rw [difference,error,error,wave_twice hr]
  ring

private theorem sin_abs (y : ℝ) : |Real.sin y| ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩

private theorem wave_abs (r : ℝ) : |wave r| ≤ Real.sqrt r := by
  rw [wave, abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (sin_abs _) (Real.sqrt_nonneg r)

private theorem radial_sublinear : Tendsto (fun r ↦ error r/r) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlim := (tendsto_id.const_div_atTop (1:ℝ)).add (Real.tendsto_sqrt_atTop.const_div_atTop 1)
  rw [zero_add] at hlim
  apply squeeze_zero' (.of_forall (fun _ ↦ abs_nonneg _)) _ hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hs := Real.sqrt_pos.mpr hr
  rw [abs_div,abs_of_pos hr]
  calc
    |error r|/r ≤ (1+Real.sqrt r)/r := by
      apply div_le_div_of_nonneg_right _ hr.le
      exact (abs_add_le (-1:ℝ) (wave r)).trans (by simpa using add_le_add_left (wave_abs r) 1)
    _ = _ := by
      change _ = 1/r + 1/Real.sqrt r
      field_simp
      nlinarith [Real.sq_sqrt hr.le]

private theorem dyadic_anchor (k : ℕ) : difference ((2:ℝ)^k) = -1 := by
  rw [difference_eq (by positivity),wave,Real.log_pow,
    show frequency*((k:ℝ)*Real.log 2) = (k:ℝ)*Real.pi by rw [← frequency_log_two]; ring,
    Real.sin_nat_mul_pi,mul_zero,mul_zero,add_zero]

private theorem wave_increment {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    |wave (r+s)-wave r| ≤ (1+frequency)*s/Real.sqrt r := by
  have hr' : 0 < r+s := by linarith
  have hroot := Real.sqrt_pos.mpr hr
  have hd : Real.sqrt r ≤ Real.sqrt (r+s) := Real.sqrt_le_sqrt (by linarith)
  have hdiff : Real.sqrt (r+s)-Real.sqrt r ≤ s/Real.sqrt r := by
    apply (le_div_iff₀ hroot).mpr
    nlinarith [Real.sq_sqrt hr.le,Real.sq_sqrt hr'.le,
      mul_nonneg (sub_nonneg.mpr hd) (Real.sqrt_nonneg (r+s))]
  have hlog : Real.log (r+s)-Real.log r ≤ s/r := by
    rw [← Real.log_div hr'.ne' hr.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hr' hr)).trans ?_
    field_simp
    linarith
  have hlogpos := Real.log_le_log hr (show r ≤ r+s by linarith)
  let hw (t : ℝ) := Real.sin (frequency * Real.log t)
  have hsine : |hw (r+s)-hw r| ≤ frequency*(s/r) := by
    apply (Real.abs_sin_sub_sin_le _ _).trans
    rw [← mul_sub,abs_mul,abs_of_pos frequency_pos,abs_of_nonneg (sub_nonneg.mpr hlogpos)]
    exact mul_le_mul_of_nonneg_left hlog frequency_pos.le
  have he : wave (r+s)-wave r =
      (Real.sqrt (r+s)-Real.sqrt r)*hw (r+s) + Real.sqrt r*(hw (r+s)-hw r) := by
    dsimp [wave,hw]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hd),abs_of_pos hroot]
  calc
    _ ≤ (s/Real.sqrt r)*1 + Real.sqrt r*(frequency*(s/r)) :=
      add_le_add (mul_le_mul hdiff (sin_abs _) (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hsine hroot.le)
    _ = (1+frequency)*s/Real.sqrt r := by
      field_simp
      linear_combination frequency*s*(Real.sq_sqrt hr.le)

private def slopeConstant := (2+Real.sqrt 2)*(1+frequency)

private theorem increment {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    |difference (r+s)-difference r| ≤ slopeConstant*s/Real.sqrt r := by
  have hr' : 0 < r+s := by linarith
  rw [difference_eq hr',difference_eq hr,show -1+(2+Real.sqrt 2)*wave (r+s) -
    (-1+(2+Real.sqrt 2)*wave r) = (2+Real.sqrt 2)*(wave (r+s)-wave r) by ring,
    abs_mul,abs_of_pos (show 0 < 2+Real.sqrt 2 by positivity)]
  refine (mul_le_mul_of_nonneg_left (wave_increment hr hs) (by positivity)).trans_eq ?_
  unfold slopeConstant
  ring

private theorem adjacent_increments :
    Tendsto (fun n : ℕ ↦ difference ((n:ℝ)+1)-difference n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (.of_forall (fun _ ↦ abs_nonneg _)) _
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop slopeConstant)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simpa using increment (r := (n:ℝ)) (by positivity) (s := 1) (by norm_num)

private theorem good_blocks (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, j ≤ m → |difference (↑(2^k+j : ℕ)) + 1| < ε := by
  have hlim := (Real.tendsto_sqrt_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))).const_div_atTop (slopeConstant*m)
  filter_upwards [hlim.eventually_lt_const hε] with k hk
  intro j hj
  have h := increment (r := (2:ℝ)^k) (by positivity) (s := (j:ℝ)) (by positivity)
  rw [dyadic_anchor,sub_neg_eq_add] at h
  push_cast
  apply h.trans_lt
  refine lt_of_le_of_lt ?_ hk
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by dsimp [slopeConstant]; have := frequency_pos; positivity)

private theorem phase_negative : Real.sin (frequency*Real.log 3) < 0 := by
  have ha := mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)) frequency_pos
  have hb := mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2*2)) frequency_pos
  rw [frequency_log_two] at ha
  rw [Real.log_mul (by norm_num) (by norm_num),mul_add,frequency_log_two] at hb
  rw [← Real.sin_sub_two_pi (frequency*Real.log 3)]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

private theorem off_anchor (k : ℕ) :
    difference (↑(3*4^k : ℕ)) = -1 + ((2+Real.sqrt 2)*Real.sin (frequency*Real.log 3))*Real.sqrt (3*4^k) := by
  push_cast
  rw [difference_eq (by positivity),wave,Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,show Real.log 4 = Real.log 2 + Real.log 2 by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
  rw [show frequency*(Real.log 3 + (k:ℝ)*(Real.log 2+Real.log 2)) =
      frequency*Real.log 3 + (k:ℝ)*(2*Real.pi) by rw [← frequency_log_two]; ring,
    Real.sin_add_nat_mul_two_pi]
  ring

private theorem excursions : Tendsto (fun k : ℕ ↦ |difference (↑(3*4^k : ℕ))|) atTop atTop := by
  have ht : Tendsto (fun k : ℕ ↦ (3:ℝ)*4^k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).const_mul_atTop (by norm_num)
  let c := -((2+Real.sqrt 2)*Real.sin (frequency*Real.log 3))
  have hc : 0 < c := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) phase_negative)
  apply tendsto_atTop_mono _ ((Real.tendsto_sqrt_atTop.comp ht).const_mul_atTop hc)
  intro k
  rw [off_anchor]
  dsimp only [c,Function.comp_apply]
  linarith [neg_le_abs (-1+((2+Real.sqrt 2)*Real.sin (frequency*Real.log 3))*Real.sqrt ((3:ℝ)*4^k))]

private theorem no_tail_bound : ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |difference n| ≤ C := by
  rintro ⟨C,h⟩
  have ht : Tendsto (fun k : ℕ ↦ 3*4^k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (by omega : (4:ℕ)^k ≤ 3*4^k))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨k,hl,hu⟩ := ((ht.eventually h).and (excursions.eventually_gt_atTop C)).exists
  exact hu.not_ge hl

/-- Exact values at every dyadic anchor and vanishing adjacent increments are
compatible with divergent excursions on another explicit integer sequence. -/
theorem dyadic_anchors_and_unbounded_excursions :
    Tendsto (fun n : ℕ ↦ error n/n) atTop (𝓝 0) ∧
    (∀ r : ℝ, difference r = 2*error r-error (2*r)) ∧
    (∀ k : ℕ, difference (↑(2^k : ℕ)) = -1) ∧
    Tendsto (fun n : ℕ ↦ difference ((n:ℝ)+1)-difference n) atTop (𝓝 0) ∧
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, j ≤ m →
      |difference (↑(2^k+j : ℕ)) + 1| < ε) ∧
    Tendsto (fun k : ℕ ↦ |difference (↑(3*4^k : ℕ))|) atTop atTop ∧
    (¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |difference n| ≤ C) := by
  exact ⟨radial_sublinear.comp tendsto_natCast_atTop_atTop,fun _ ↦ rfl,
    fun k ↦ by simpa using dyadic_anchor k,adjacent_increments,fun m _ ↦ good_blocks m,
    excursions,no_tail_bound⟩

end CompactDualSpectrum.SquareDyadicCounterexample

#print axioms CompactDualSpectrum.SquareDyadicCounterexample.dyadic_anchors_and_unbounded_excursions
