import CompactPrimeTorus
import SplitModeOrthogonality
import Mathlib.NumberTheory.LSeries.PrimesInAP

noncomputable section
open Finset
namespace CompactDualSpectrum.PrimeTorus

/-- Continuity at the central scale preserves positive signed weight on a
short multiplicative interval to its right. -/
private theorem exists_ratio (W : ℝ → ℝ) (hW : Continuous W)
    (h1 : 0 < W 1) (hh : W (1/2) = 0) :
    ∃ q : ℝ, 1 < q ∧ q ≤ 2 ∧ ∀ t : ℝ, 1 ≤ t → t ≤ q → W 1 ≤ 2*W t - W (t/2) := by
  have hcont : Continuous (fun t : ℝ ↦ 2*W t - W (t/2)) := by fun_prop
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 1)) (W 1) h1
  let e := min 1 (δ/2)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heδ : e ≤ δ/2 := min_le_right _ _
  refine ⟨1+e, by linarith, by linarith, ?_⟩
  intro t ht hu
  have htδ : dist t 1 < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have h := hnear htδ
  rw [hh, sub_zero, Real.dist_eq, abs_lt] at h
  linarith [h.1]

private theorem band_bound (W : ℝ → ℝ) {c q C x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hq : q ≤ 2) (hband : ∀ t, 1 ≤ t → t ≤ q → c ≤ 2*W t - W (t/2))
    (habs : ∑ p ∈ splitPrimes ⌊4*x⌋₊, |primeWeight W x p| ≤ C*Real.sqrt x)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p % 4 = 1 ∧ x ≤ p ∧ (p:ℝ) ≤ x*q) :
    ∑ p ∈ s, Real.log p / p ≤ C / (c*Real.sqrt x) := by
  have hsub : s ⊆ splitPrimes ⌊4*x⌋₊ := by
    intro p hp
    obtain ⟨hprime, hmod, _, hupper⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, Nat.le_floor (by nlinarith)⟩, hprime, hmod⟩
  have hle : (c*x) * (∑ p ∈ s, Real.log p / p) ≤ C*Real.sqrt x := by
    rw [mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun p ↦ |primeWeight W x p|) fun p hp ↦ ?_) ?_
    · change c*x*(Real.log p / p) ≤ |primeWeight W x p|
      obtain ⟨hprime, _, hlo, hhi⟩ := hs p hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hlog := Real.log_natCast_nonneg p
      have hw := hband (p/x) ((one_le_div hx).mpr hlo) ((div_le_iff₀ hx).mpr (by linarith))
      rw [show (p:ℝ)/x/2 = p/(2*x) by ring] at hw
      have hreduce : c*x*(Real.log p / p) ≤ c*Real.log p := by
        rw [mul_div_assoc', div_le_iff₀ hp0]
        nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (mul_nonneg hc.le hlog)]
      refine hreduce.trans (le_trans ?_ (le_abs_self _))
      unfold primeWeight
      nlinarith [mul_nonneg hlog (sub_nonneg.mpr hw), mul_nonneg hlog hc.le]
    · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)).trans habs
  have hsqrt := Real.sq_sqrt hx.le
  apply (le_div_iff₀ (mul_pos hc (Real.sqrt_pos.2 hx))).2
  apply le_of_mul_le_mul_right (a := Real.sqrt x) _ (Real.sqrt_pos.2 hx)
  calc
    _ = (c*x)*(∑ p ∈ s, Real.log p / p) := by linear_combination (c*(∑ p ∈ s, Real.log p / p))*hsqrt
    _ ≤ _ := hle

private theorem split_prime_log_div_diverges :
    ¬ Summable (fun p : ℕ ↦ if p.Prime ∧ p % 4 = 1 then Real.log p / p else 0) := by
  intro hs
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (a := (1 : ZMod 4)) isUnit_one
  refine hs.congr fun p ↦ ?_
  have hz : (p : ZMod 4) = 1 ↔ p % 4 = 1 := by
    rw [← (ZMod.val_injective 4).eq_iff, ZMod.val_natCast, ZMod.val_one_eq_one_mod]
  by_cases hp : p.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, hz,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    split_ifs <;> simp
  · simp [hp]

/-- For every continuous window positive at 1 and vanishing at 1/2, the
absolute values of the actual signed split-prime coefficients have no uniform
square-root bound, even when both scales have already been paired prime by prime.
This holds at the physical cutoff floor(4x). -/
theorem split_prime_variation_not_sqrt (W : ℝ → ℝ) (hW : Continuous W) (h1 : 0 < W 1)
    (hh : W (1/2) = 0) :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → ∑ p ∈ splitPrimes ⌊4*x⌋₊, |primeWeight W x p| ≤ C*Real.sqrt x := by
  rintro ⟨C, hC⟩
  obtain ⟨q, hq, hq2, hband⟩ := exists_ratio W hW h1 hh
  have hq0 : 0 < q := by linarith
  let r := (Real.sqrt q)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by simpa using (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq))
  have hgeo := (summable_geometric_of_lt_one hr hr1).mul_left (|C| / (2*W 1))
  have exists_band (p : ℕ) : ∃ j : ℕ, 4 ≤ p →
      4*q^j ≤ (p:ℝ) ∧ (p:ℝ) ≤ (4*q^j)*q := by
    by_cases hp : 4 ≤ p
    · have hp' : 4 ≤ (p:ℝ) := by exact_mod_cast hp
      obtain ⟨j, hlo, hup⟩ := exists_nat_pow_near (show 1 ≤ (p:ℝ)/4 by linarith) hq
      rw [pow_succ] at hup
      exact ⟨j, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  let j := fun p ↦ (exists_band p).choose
  have hj {p : ℕ} (hp : p.Prime ∧ p % 4 = 1) :
      4*q^(j p) ≤ (p:ℝ) ∧ (p:ℝ) ≤ (4*q^(j p))*q :=
    (exists_band p).choose_spec (by have := hp.1.two_le; omega)
  apply split_prime_log_div_diverges
  apply summable_of_sum_le (c := ∑' k : ℕ, (|C| / (2*W 1))*r^k)
  · intro p
    dsimp
    split_ifs
    · exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  intro u
  let s := u.filter fun p ↦ p.Prime ∧ p % 4 = 1
  rw [← sum_filter]
  change (∑ p ∈ s, Real.log p / p) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image j)
    (fun p hp ↦ mem_image_of_mem j hp) (fun p : ℕ ↦ Real.log p / p)]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (hgeo.sum_le_tsum (s.image j) (fun _ _ ↦ mul_nonneg (div_nonneg (abs_nonneg _) (by linarith)) (pow_nonneg hr _)))
  let x := 4*q^k
  have hx4 : 4 ≤ x := by dsimp [x]; linarith [one_le_pow₀ hq.le (n := k)]
  have hx : 0 < x := by linarith
  have hs : ∀ p ∈ s.filter (fun p ↦ j p = k), p.Prime ∧ p % 4 = 1 ∧ x ≤ p ∧ (p:ℝ) ≤ x*q := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    have hh' := (mem_filter.mp hp).2
    obtain ⟨hlo, hup⟩ := hj hh'
    rw [he] at hlo hup
    exact ⟨hh'.1, hh'.2, hlo, hup⟩
  have bound := band_bound W h1 hx hq2 hband (hC x hx4) _ hs
  refine bound.trans ?_
  have hsqrt : Real.sqrt x = 2*(Real.sqrt q)^k := by
    have hsqp : Real.sqrt (q^k) = (Real.sqrt q)^k := by
      suffices ∀ n : ℕ, Real.sqrt (q^n) = (Real.sqrt q)^n from this k
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq0.le k), ih, pow_succ]
    rw [show x = 4*q^k by rfl, Real.sqrt_mul (by norm_num), hsqp]
    norm_num
  rw [hsqrt]
  calc
    _ ≤ |C|/(W 1*(2*(Real.sqrt q)^k)) := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    _ = _ := by dsimp [r]; rw [inv_pow]; ring

/-- At scale x=p the single resonant prime already forces a large diagonal
entry in the second moment of the first-prime modes across a common period. -/
theorem split_prime_mode_energy_at_prime (W : ℝ → ℝ) (hh : W (1/2) = 0)
    {p : ℕ} (hp : p.Prime) (hs : p % 4 = 1) (Q : ℕ)
    (hQ : ∀ q ∈ splitPrimes (4*p), q ∣ Q) :
    (Q : ℝ) * ((4 * Real.log p * W 1)^2 * ((p:ℝ)-1)) ≤
      ∑ a ∈ range Q, (∑ q ∈ splitPrimes (4*p),
        primeWeight W p q * primeCoprimalityMode q a)^2 := by
  rw [primeCoprimalityMode_second_moment _ _ (fun q hq ↦ (mem_filter.mp hq).2.1) hQ]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw : primeWeight W p p = 4 * Real.log p * W 1 := by
    simp only [primeWeight, div_self hp0, show (p : ℝ)/(2*p) = 1/2 by field_simp, hh]
    ring
  rw [← hw]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Q)
  have hmem : p ∈ splitPrimes (4*p) :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, by omega⟩, hp, hs⟩
  apply single_le_sum (f := fun q : ℕ ↦ (primeWeight W p q)^2 * ((q : ℝ)-1)) _ hmem
  intro q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.1.one_le
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq1)

/-- For any proposed constant there are arbitrarily late split-prime scales
where the mean square of the first-prime modes exceeds that constant times x. -/
theorem split_prime_mode_energy_excursion (W : ℝ → ℝ) (h1 : 0 < W 1) (hh : W (1/2) = 0)
    (C : ℝ) (n : ℕ) : ∃ p : ℕ, n < p ∧ p.Prime ∧ p % 4 = 1 ∧ ∀ Q : ℕ, 0 < Q →
      (∀ q ∈ splitPrimes (4*p), q ∣ Q) →
      (Q : ℝ)*C*p < ∑ a ∈ range Q, (∑ q ∈ splitPrimes (4*p),
        primeWeight W p q * primeCoprimalityMode q a)^2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp ((|C|+1)/(W 1)))
  obtain ⟨p, hpmax, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max n m) (q := 4) (a := 1) (by decide) (by decide)
  have hsplit : p % 4 = 1 := hmod
  have hm' : (m : ℝ) < p := by exact_mod_cast (le_max_right n m).trans_lt hpmax
  have hlog := (Real.lt_log_iff_exp_lt (show 0 < (p:ℝ) by exact_mod_cast hp.pos)).mpr (hm.trans hm')
  have hprod := (div_lt_iff₀ h1).mp hlog
  have habs := abs_nonneg C
  have hC : 2*C < (4*Real.log p*W 1)^2 := by
    nlinarith [le_abs_self C, sq_nonneg (4*Real.log p*W 1 - 1)]
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  refine ⟨p, (le_max_left _ _).trans_lt hpmax, hp, hsplit, fun Q hQpos hQ ↦ ?_⟩
  apply lt_of_lt_of_le _ (split_prime_mode_energy_at_prime W hh hp hsplit Q hQ)
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hQpos)
  calc
    C*(p:ℝ) < (4*Real.log p*W 1)^2*(p/2) := by
      nlinarith [mul_pos (sub_pos.mpr hC) (by linarith : 0 < (p : ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end CompactDualSpectrum.PrimeTorus
#print axioms CompactDualSpectrum.PrimeTorus.split_prime_variation_not_sqrt
#print axioms CompactDualSpectrum.PrimeTorus.split_prime_mode_energy_at_prime
#print axioms CompactDualSpectrum.PrimeTorus.split_prime_mode_energy_excursion
