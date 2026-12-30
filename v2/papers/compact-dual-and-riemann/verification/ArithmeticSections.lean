import ZeroAdjoint
import FractionalPartMellin

/-! Classical comparison, separate from the native datum.
The reciprocal array below is its formula evaluated in ℂ. The complex
power and subtraction of the continuum term are external operations.
Only the classical zero equation and the exclusion of trivial zeros
are used in the pointwise conclusions. -/

namespace CompactDualSpectrum
open CompactDualKernelRoot
open scoped ComplexConjugate Topology
open MeasureTheory Filter

noncomputable section

/-- The scalar realization of the arithmetic array, indexed from n = 1. -/
def axisWeight (n k j : ℕ) : ℂ :=
  ((n : ℂ)⁻¹)^2 * ((n : ℂ)⁻¹)^k * (1 - (n : ℂ)⁻¹)^j

theorem axisWeight_children (n k j : ℕ) :
    axisWeight n (k+1) j = (n : ℂ)⁻¹ * axisWeight n k j ∧
    axisWeight n k (j+1) = (1 - (n : ℂ)⁻¹) * axisWeight n k j ∧
    axisWeight n (k+1) j + axisWeight n k (j+1) = axisWeight n k j := by
  unfold axisWeight
  simp only [pow_succ]
  constructor
  · ring
  constructor <;> ring

/-- Reproduction of a scaled input leaves the same scale on the entire
array, even when the adjoint has a different effect from the inverse. -/
theorem axisWeight_loop (s : ℂ) (t : ℝ) (m n k j : ℕ) :
    reproducedLoop s s t m (axisWeight n k j • radialResponse s) =
      (returnedConstant s t m * axisWeight n k j) • radialResponse s ∧
    reproducedLoop s (conj (1 - s)) t m (axisWeight n k j • radialResponse s) =
      axisWeight n k j • radialResponse s := by
  refine ⟨?_, reproducedLoop_reflected _ _ _ _⟩
  rw [reproducedLoop_same, twoSidedStep_eq, smul_smul, returnedConstant_eq,
    scaleCharacter_normSq]

/-- Observe the constant coefficient after the original adjoint. -/
def returnedWeight (s : ℂ) (t : ℝ) (m n k j : ℕ) : ℂ :=
  PowerSeries.coeff 0 (reproducedLoop s s t m (axisWeight n k j • radialResponse s))

theorem returnedWeight_eq (s : ℂ) (t : ℝ) (m n k j : ℕ) :
    returnedWeight s t m n k j = returnedConstant s t m * axisWeight n k j := by
  rw [returnedWeight, (axisWeight_loop s t m n k j).1, map_smul,
    radialResponse_normalized, smul_eq_mul, mul_one]

/-- The complementary split is exact after the loop, at every parameter. -/
theorem returnedWeight_children (s : ℂ) (t : ℝ) (m n k j : ℕ) :
    returnedWeight s t m n (k+1) j = (n : ℂ)⁻¹ * returnedWeight s t m n k j ∧
    returnedWeight s t m n k (j+1) = (1 - (n : ℂ)⁻¹) * returnedWeight s t m n k j ∧
    returnedWeight s t m n (k+1) j + returnedWeight s t m n k (j+1) =
      returnedWeight s t m n k j := by
  obtain ⟨h,g,_⟩ := axisWeight_children n k j
  simp only [returnedWeight_eq, h, g]
  constructor
  · ring
  constructor <;> ring

/-- The scalar form of the two roles of a single view. Its first action
advances every parent and its double action on v recovers the base.
Allowing every complex multiplier still determines v uniquely. -/
theorem returnedWeight_test (s : ℂ) (t : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (v : ℂ) :
    (∃ u : ℂ, (∀ k j, returnedWeight s t m n (k+1) j = u * returnedWeight s t m n k j) ∧
        u * (u * v) = returnedWeight s t m n 0 0) ↔
      v = returnedConstant s t m := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hc : returnedConstant s t m ≠ 0 := by
    rw [returnedConstant_eq]
    exact_mod_cast (Real.exp_pos _).ne'
  have base : returnedWeight s t m n 0 0 = ((n : ℂ)⁻¹)^2 * returnedConstant s t m := by
    simp [returnedWeight_eq, axisWeight, mul_comm]
  have live : ((n : ℂ)⁻¹)^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hn0)
  constructor
  · rintro ⟨u,step,start⟩
    have hu : u = (n : ℂ)⁻¹ := by
      have h := (step 0 0).symm.trans (returnedWeight_children s t m n 0 0).1
      have hbase : returnedWeight s t m n 0 0 ≠ 0 := by rw [base]; exact mul_ne_zero live hc
      exact mul_right_cancel₀ hbase h
    rw [hu, ← mul_assoc, ← pow_two, base] at start
    exact mul_left_cancel₀ live start
  · intro hv
    rw [hv]
    exact ⟨(n : ℂ)⁻¹, fun k j => (returnedWeight_children s t m n k j).1,
      by rw [← mul_assoc, ← pow_two, base]⟩

/-- Reproducing the base from the original unit at just one positive
index and time 1 is already equivalent to full adjoint return. -/
theorem returnedWeight_unit_iff (s : ℂ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∃ u : ℂ, (∀ k j, returnedWeight s 1 m n (k+1) j = u * returnedWeight s 1 m n k j) ∧
        u * (u * 1) = returnedWeight s 1 m n 0 0) ↔
      ∀ (t : ℝ) (l : ℕ) (F : PowerSeries ℂ), reproducedLoop s s t l F = F := by
  rw [returnedWeight_test s 1 m hn]
  constructor
  · intro e t l F
    rw [returnedConstant_eq] at e
    have h := Complex.ofReal_eq_one.mp e.symm
    rw [Real.exp_eq_one_iff] at h
    have fixed := (fixed_label_iff_line s).mpr (by linarith)
    have ret := reproducedLoop_reflected s t l F
    rw [fixed] at ret
    exact ret
  · intro ret
    rw [returnedConstant, ret, radialResponse_normalized]

/-- The weighted finite section with the continuum contribution removed. -/
def axisSection (s : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, axisWeight n 0 0 * (n : ℂ) ^ (2 - s)) -
    ((N : ℂ) ^ (1 - s) - 1) / (1 - s)

private theorem axis_term (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    axisWeight n 0 0 * (n : ℂ) ^ (2 - s) = (n : ℂ) ^ (-s) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [axisWeight, Complex.cpow_sub _ _ hn0, Complex.cpow_two, Complex.cpow_neg]
  simp only [pow_zero, mul_one]
  field_simp

private theorem axis_abel {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, axisWeight n 0 0 * (n : ℂ) ^ (2 - s)) =
      (N : ℂ) ^ (-s) * (N : ℂ) -
      ∫ x in Set.Ioc (1 : ℝ) N, (-s) * (x : ℂ) ^ (-s - 1) * (⌊x⌋₊ : ℂ) := by
  let f := fun x : ℝ => (x : ℂ) ^ (-s)
  let c := fun n : ℕ => if n = 0 then (0 : ℂ) else 1
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs)
  have count (n : ℕ) : (∑ k ∈ Finset.Icc 0 n, c k) = (n : ℂ) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le, Finset.sum_insert (by simp)]
    have h : (∑ k ∈ Finset.Icc (0 + 1) n, c k) = ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact if_neg (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
    rw [h]
    simp [c, Nat.card_Icc]
  have hd : ∀ x ∈ Set.Icc (1 : ℝ) N, DifferentiableAt ℝ f x := fun x hx =>
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le hx.1).ne' hs0
  have hi : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) N) :=
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_ofReal_cpow (s := -s) zero_lt_one (by simpa using hs))).mono_set
        Set.Icc_subset_Ici_self
  have a := sum_mul_eq_sub_integral_mul₀' c (f := f) (by simp [c]) N
    (by simpa using hd) (by simpa using hi)
  simp only [count] at a
  rw [← Finset.insert_Icc_add_one_left_eq_Icc N.zero_le, Finset.sum_insert (by simp),
      show c 0 = 0 by simp [c], mul_zero, zero_add, zero_add] at a
  refine Eq.trans ?_ (a.trans ?_)
  · apply Finset.sum_congr rfl
    intro n hn
    have pos := (Finset.mem_Icc.mp hn).1
    rw [axis_term s pos]
    simp [c, f, Nat.ne_of_gt pos]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    exact congrArg (fun y : ℂ => y * (⌊x⌋₊ : ℂ))
      (show deriv f x = -s * (x : ℂ) ^ (-s - 1) from
        Complex.deriv_ofReal_cpow_const (zero_lt_one.trans hx.1).ne' hs0)

/-- Exact Abel summation of a finite endpoint. The only remaining
integrand is the fractional-part tail. -/
theorem axisSection_eq_tail {s : ℂ} (hs : s ∈ criticalStrip) {N : ℕ} (hN : 1 ≤ N) :
    axisSection s N = 1 - s *
      ∫ x : ℝ in (1 : ℝ)..(N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hneg : -1 < (-s).re := by rw [Complex.neg_re]; exact neg_lt_neg hs.2
  have hden : 1 - s ≠ 0 := sub_ne_zero.mpr (by
    intro eq
    have := hs.2
    rw [← eq, Complex.one_re] at this
    exact lt_irrefl _ this)
  have hc : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.Ioc 1 N) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hN').mp
      (intervalIntegral.intervalIntegrable_cpow' hneg)
  have hf := (fractTail_integrableOn hs.1).mono_set
    (show Set.Ioc (1 : ℝ) N ⊆ Set.Ioi 1 from fun _ hx => hx.1)
  have hab :
      (∫ x in Set.Ioc (1 : ℝ) N, (-s) * (x : ℂ) ^ (-s - 1) * (⌊x⌋₊ : ℂ)) =
      -s * ((∫ x in Set.Ioc (1 : ℝ) N, (x : ℂ) ^ (-s)) -
        ∫ x in Set.Ioc (1 : ℝ) N, ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    rw [← integral_sub hc hf]
    refine Eq.trans ?_ (MeasureTheory.integral_const_mul
      (μ := volume.restrict (Set.Ioc (1 : ℝ) N)) (-s)
      (fun x : ℝ => (x : ℂ) ^ (-s) - ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)))
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx0 := zero_lt_one.trans hx.1
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hfloor : (⌊x⌋₊ : ℂ) = (x : ℂ) - ((Int.fract x : ℝ) : ℂ) := by
      have h1 : (⌊x⌋₊ : ℝ) = (⌊x⌋ : ℝ) := natCast_floor_eq_intCast_floor hx0.le
      have h2 : (⌊x⌋ : ℝ) = x - Int.fract x := by
        have := Int.self_sub_floor x
        linarith
      rw [← Complex.ofReal_natCast, h1, h2, Complex.ofReal_sub]
    have hp : (x : ℂ) ^ (-s) = (x : ℂ) * (x : ℂ) ^ (-s - 1) := by
      rw [Complex.cpow_sub _ _ hxne, Complex.cpow_one]
      field_simp
    rw [hfloor, hp]
    ring
  have hh : (∫ x in Set.Ioc (1 : ℝ) N, (x : ℂ) ^ (-s)) =
      ((N : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    rw [← intervalIntegral.integral_of_le hN', integral_cpow (.inl hneg)]
    simp [show -s + 1 = 1 - s by ring]
  have hp : (N : ℂ) ^ (-s) * N = (N : ℂ) ^ (1 - s) := by
    rw [show 1 - s = -s + 1 by ring, Complex.cpow_add _ _ hN0, Complex.cpow_one]
  rw [axisSection, axis_abel hs.1, hab, hp, hh, intervalIntegral.integral_of_le hN']
  field_simp
  ring

/-- At an actual nontrivial zero the corrected arithmetic sums tend
to the reciprocal of its complementary label. -/
theorem axisSection_at_strip_zero {s : ℂ} (hs : s ∈ criticalStrip) (hz : riemannZeta s = 0) :
    Tendsto (axisSection s) atTop (𝓝 ((1 - s)⁻¹)) := by
  have hs1 : s ≠ 1 := by
    intro eq
    have := hs.2
    rw [eq, Complex.one_re] at this
    exact lt_irrefl _ this
  have val : 1 - s * fractTailIntegral s = (1 - s)⁻¹ := by
    rw [fractTailIntegral_eq_of_re_pos hs.1 hs1, hz, zero_div, sub_zero,
      show s - 1 = -(1 - s) by ring, div_neg]
    have hn := sub_ne_zero.mpr (Ne.symm hs1)
    field_simp
    ring
  rw [← val, fractTailIntegral_eq]
  have h := intervalIntegral_tendsto_integral_Ioi 1 (fractTail_integrableOn hs.1)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (tendsto_const_nhds.sub (tendsto_const_nhds.mul h)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (axisSection_eq_tail hs hN).symm

/-- Both values use the same endpoint and the same positive coefficients.
The reflected root is supplied by the existing functional equation. -/
theorem axisSection_zero_pair {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ k : ℕ, s = -2 * (k + 1)) :
    Tendsto (axisSection s) atTop (𝓝 ((1-s)⁻¹)) ∧
    Tendsto (axisSection (1-s)) atTop (𝓝 s⁻¹) ∧
    Tendsto (fun N => (1-s) * axisSection s N - s * axisSection (1-s) N)
      atTop (𝓝 0) := by
  let r : ArithmeticRoot := ⟨s, arithmetic_coverage hz hnt⟩
  obtain ⟨q,hq,hqz⟩ := exists_reflected_zeta_root r hz
  have strip := nontrivial_zero_mem_strip hz hnt
  have h := axisSection_at_strip_zero strip hz
  have g := axisSection_at_strip_zero q.property.1 hqz
  change q.val = 1 - s at hq
  rw [hq, sub_sub_cancel] at g
  have hs := Complex.ne_zero_of_re_pos strip.1
  have hc : 1 - s ≠ 0 :=
    Complex.ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.mpr strip.2)
  refine ⟨h,g,?_⟩
  simpa only [mul_inv_cancel₀ hc, mul_inv_cancel₀ hs, sub_self] using
    (h.const_mul (1-s)).sub (g.const_mul s)

/-- Compare the unscaled sums with the conjugate of the partner.
Their natural normalization removes both denominators. -/
def axisMismatch (s : ℂ) (N : ℕ) : ℂ :=
  (1-s) * conj s * (axisSection s N - conj (axisSection (1-s) N))

/-- Exact limit, with no assumed equality between the two labels. -/
theorem axisMismatch_limit {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ k : ℕ, s = -2 * (k + 1)) :
    Tendsto (axisMismatch s) atTop (𝓝 (s + conj s - 1)) := by
  obtain ⟨h,g,_⟩ := axisSection_zero_pair hz hnt
  have strip := nontrivial_zero_mem_strip hz hnt
  have hs : conj s ≠ 0 := Complex.ne_zero_of_re_pos (by rw [Complex.conj_re]; exact strip.1)
  have hc : 1 - s ≠ 0 :=
    Complex.ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.mpr strip.2)
  have e : (1-s) * conj s * ((1-s)⁻¹ - conj (s⁻¹)) = s + conj s - 1 := by
    rw [map_inv₀]
    field_simp
    ring
  rw [← e]
  exact (h.sub ((Complex.continuous_conj.tendsto _).comp g)).const_mul ((1-s) * conj s)

/-- Actual return multiplier, computed from the two weighted sections.
There is no restriction on the scale or the number of reproductions. -/
theorem axisMismatch_return {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ k : ℕ, s = -2 * (k + 1)) (t : ℝ) (m : ℕ) :
    Tendsto (fun N => (Real.exp ((axisMismatch s N).re * t) : ℂ))
      atTop (𝓝 (returnedConstant s t m)) := by
  have h := (Complex.continuous_re.tendsto _).comp (axisMismatch_limit hz hnt)
  have e : (s + conj s - 1).re = 2 * s.re - 1 := by
    rw [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re]
    ring
  rw [returnedConstant_eq, ← e]
  exact (Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp (h.mul_const t))

/-- The normalized difference tends to zero exactly when the actual
positive adjoint returns every coefficient of every response. -/
theorem axisMismatch_zero_iff_return {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ k : ℕ, s = -2 * (k + 1)) :
    Tendsto (axisMismatch s) atTop (𝓝 0) ↔
      ∀ (t : ℝ) (m : ℕ) (F : PowerSeries ℂ), reproducedLoop s s t m F = F := by
  have h := axisMismatch_limit hz hnt
  constructor
  · intro vanishes t m F
    have e := tendsto_nhds_unique h vanishes
    have fixed : conj (1-s) = s := by
      rw [map_sub, map_one, sub_eq_iff_eq_add]
      exact (sub_eq_zero.mp e).symm
    have r := reproducedLoop_reflected s t m F
    rw [fixed] at r
    exact r
  · intro ret
    have a := ret 1 0 (radialResponse s)
    rw [reproducedLoop_same] at a
    have fixed := (fixed_label_iff_line s).mpr
      ((twoSidedStep_return_iff s one_ne_zero (radialResponse_ne_zero s)).mp a)
    rw [map_sub, map_one, sub_eq_iff_eq_add] at fixed
    rwa [sub_eq_zero.mpr fixed.symm] at h

/-- Scaling a vanishing section is invisible. Scaling only its arithmetic
part while keeping the same correction detects exactly the multiplier one.
This distinction holds at every genuine nontrivial zero. -/
theorem axisSection_scaling {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ k : ℕ, s = -2 * (k + 1)) (c : ℂ) :
    Tendsto (fun N => c * (axisSection s N - (1-s)⁻¹)) atTop (𝓝 0) ∧
    (Tendsto (fun N => c * axisSection s N - (1-s)⁻¹) atTop (𝓝 0) ↔ c = 1) := by
  have h := (axisSection_zero_pair hz hnt).1
  have strip := nontrivial_zero_mem_strip hz hnt
  have nz : 1 - s ≠ 0 :=
    Complex.ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.mpr strip.2)
  have v : Tendsto (fun N => axisSection s N - (1-s)⁻¹) atTop (𝓝 0) := by
    simpa only [sub_self] using h.sub_const ((1-s)⁻¹)
  refine ⟨by simpa only [mul_zero] using v.const_mul c, ?_⟩
  constructor
  · intro g
    have e := sub_eq_zero.mp (tendsto_nhds_unique ((h.const_mul c).sub_const ((1-s)⁻¹)) g)
    exact mul_right_cancel₀ (inv_ne_zero nz) (e.trans (one_mul _).symm)
  · rintro rfl
    simpa only [one_mul] using v

/-- A test with neither normalization factor in its statement. -/
theorem axisSection_adjoint_iff {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ k : ℕ, s = -2 * (k + 1)) :
    Tendsto (fun N => axisSection s N - conj (axisSection (1-s) N)) atTop (𝓝 0) ↔
      ∀ (t : ℝ) (m : ℕ) (F : PowerSeries ℂ), reproducedLoop s s t m F = F := by
  rw [← axisMismatch_zero_iff_return hz hnt]
  have strip := nontrivial_zero_mem_strip hz hnt
  have hc : 1 - s ≠ 0 :=
    Complex.ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.mpr strip.2)
  have hcs : conj s ≠ 0 := Complex.ne_zero_of_re_pos (by rw [Complex.conj_re]; exact strip.1)
  have hn := mul_ne_zero hc hcs
  constructor
  · intro g
    simpa only [axisMismatch, mul_zero] using g.const_mul ((1-s) * conj s)
  · intro g
    simpa only [axisMismatch, inv_mul_cancel_left₀ hn, mul_zero] using
      g.const_mul (((1-s) * conj s)⁻¹)

theorem axisMismatch_all_iff :
    (∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ k : ℕ, s = -2 * (k + 1)) →
      Tendsto (axisMismatch s) atTop (𝓝 0)) ↔ EveryZeroReturns := by
  unfold EveryZeroReturns
  exact forall_congr' fun _ => forall_congr' fun hz => forall_congr' fun hnt =>
    axisMismatch_zero_iff_return hz hnt

end
end CompactDualSpectrum

#print axioms CompactDualSpectrum.axisWeight_children
#print axioms CompactDualSpectrum.axisWeight_loop
#print axioms CompactDualSpectrum.returnedWeight_eq
#print axioms CompactDualSpectrum.returnedWeight_children
#print axioms CompactDualSpectrum.returnedWeight_test
#print axioms CompactDualSpectrum.returnedWeight_unit_iff
#print axioms CompactDualSpectrum.axisSection_eq_tail
#print axioms CompactDualSpectrum.axisSection_at_strip_zero
#print axioms CompactDualSpectrum.axisSection_zero_pair
#print axioms CompactDualSpectrum.axisMismatch_limit
#print axioms CompactDualSpectrum.axisMismatch_return
#print axioms CompactDualSpectrum.axisMismatch_zero_iff_return
#print axioms CompactDualSpectrum.axisSection_scaling
#print axioms CompactDualSpectrum.axisSection_adjoint_iff
#print axioms CompactDualSpectrum.axisMismatch_all_iff
