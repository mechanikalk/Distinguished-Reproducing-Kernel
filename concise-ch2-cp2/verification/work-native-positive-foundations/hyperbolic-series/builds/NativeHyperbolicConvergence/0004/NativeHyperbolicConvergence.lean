import NativeHyperbolicRemainderBounds
import NativeRationalBinomialBound

/-! Explicit rational epsilon convergence of the native hyperbolic partial
sums. No analytic completion or convergence assumption is imported. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeHyperbolicConvergence
open NativeGaussianRational (Scalar norm norm_nonneg)
open NativeHyperbolicSeries NativeHyperbolicRemainderBounds NativeRationalBinomialBound
open Lean.Grind.Semiring

theorem pow_mono (k : Nat) {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a^k ≤ b^k := by
  induction k with
  | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact product_le (Rat.pow_nonneg ha) ha ih hab

def gap (q : Rat) : Rat := (1-q)/q

theorem gap_positive (q : Rat) (hq : 0 < q) (hq1 : q < 1) : 0 < gap q := by
  exact Rat.mul_pos (show 0 < 1-q by grind) (Rat.inv_pos.mpr hq)

theorem gap_cancel (q : Rat) (hq : 0 < q) : q*(1+gap q)=1 := by
  unfold gap
  grind

theorem geometric_sixth_bound (n : Nat) (q : Rat) (hq : 0 < q) (hq1 : q < 1) (hn : 10 ≤ n) :
    q^n*(n : Rat)^6*(gap q)^6 ≤ 46080 := by
  have hp := power_lower n (gap q) hn (Rat.le_of_lt (gap_positive q hq hq1))
  have hm := Rat.mul_le_mul_of_nonneg_left hp (Rat.pow_nonneg (Rat.le_of_lt hq) (n := n))
  have hprod : q^n*(1+gap q)^n=1 := by
    rw [← Lean.Grind.CommSemiring.mul_pow,gap_cancel q hq,one_pow]
  rw [hprod] at hm
  grind

/-- Concrete inverse-square domination for the polynomial-times-geometric tail. -/
theorem geometric_quartic_bound (n : Nat) (q : Rat) (hq : 0 < q) (hq1 : q < 1) (hn : 10 ≤ n) :
    q^n*((n : Rat)+2)^4 ≤ 737280 / ((gap q)^6*(n : Rat)^2) := by
  have hn10 : (10 : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  have hnr : (0 : Rat) < n := by grind
  have hdn : 0 < (gap q)^6*(n : Rat)^2 := Rat.mul_pos (Rat.pow_pos (gap_positive q hq hq1)) (Rat.pow_pos hnr)
  have hq0 : 0 ≤ q^n := Rat.pow_nonneg (Rat.le_of_lt hq)
  have hp := pow_mono 4 (show (0 : Rat) ≤ (n : Rat)+2 by grind) (show (n : Rat)+2 ≤ 2*(n : Rat) by grind)
  have hm := Rat.mul_le_mul_of_nonneg_left hp (Rat.mul_nonneg hq0 (Rat.le_of_lt hdn))
  have hs := geometric_sixth_bound n q hq hq1 hn
  apply Rat.le_of_mul_le_mul_right (c := (gap q)^6*(n : Rat)^2) _ hdn
  have hc : (737280 / ((gap q)^6*(n : Rat)^2))*((gap q)^6*(n : Rat)^2)=737280 := by grind
  rw [hc]
  simp only [Rat.pow_succ,Rat.pow_zero] at hp hm hs ⊢
  grind

theorem exists_nat_gt (a : Rat) : ∃ N : Nat, a < (N : Rat) := by
  let N := a.ceil.toNat+1
  have hi : a.ceil < (N : Int) := by dsimp [N]; omega
  have hr : (a.ceil : Rat) < (N : Rat) := by
    have h := Rat.intCast_lt_intCast.mpr hi
    simpa only [Rat.intCast_natCast] using h
  have ha : a ≤ (a.ceil : Rat) := Rat.le_ceil
  exact ⟨N,by grind⟩

/-- Every sufficiently late polynomial-weighted geometric term is small. -/
theorem geometric_quartic_small (q epsilon : Rat) (hq0 : 0 ≤ q) (hq1 : q < 1) (he : 0 < epsilon) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → q^n*((n : Rat)+2)^4 < epsilon := by
  by_cases hq : q=0
  · subst q
    refine ⟨1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => rw [Rat.pow_succ,Rat.mul_zero,Rat.zero_mul]; exact he
  · have hqp : 0 < q := by grind
    have hd : 0 < (gap q)^6 := Rat.pow_pos (gap_positive q hqp hq1)
    have hde : 0 < (gap q)^6*epsilon := Rat.mul_pos hd he
    have hquot : 0 < 737280 / ((gap q)^6*epsilon) :=
      Rat.mul_pos (by decide) (Rat.inv_pos.mpr hde)
    obtain ⟨N,hN⟩ := exists_nat_gt (10+737280 / ((gap q)^6*epsilon))
    refine ⟨N,fun n hn => ?_⟩
    have hle : (N : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
    have hn10 : (10 : Rat) ≤ n := by grind
    have hn10' : 10 ≤ n := Rat.natCast_le_natCast.mp hn10
    have hnp : (0 : Rat) < n := by grind
    have hnbound : 737280 / ((gap q)^6*epsilon) < (n : Rat) := by grind
    have hmul := Rat.mul_lt_mul_of_pos_right hnbound hde
    have hc : (737280 / ((gap q)^6*epsilon))*((gap q)^6*epsilon)=737280 := by grind
    rw [hc] at hmul
    have hn2 := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ n by grind) (Rat.le_of_lt hnp)
    have hn2e := Rat.mul_le_mul_of_nonneg_left hn2 (Rat.le_of_lt hde)
    have hden : 0 < (gap q)^6*(n : Rat)^2 := Rat.mul_pos hd (Rat.pow_pos hnp)
    have heval : (737280 / ((gap q)^6*(n : Rat)^2))*((gap q)^6*(n : Rat)^2)=737280 := by grind
    have hsmall : 737280 / ((gap q)^6*(n : Rat)^2) < epsilon := by
      have hprod : (737280 / ((gap q)^6*(n : Rat)^2))*((gap q)^6*(n : Rat)^2) < epsilon*((gap q)^6*(n : Rat)^2) := by
        rw [heval]
        simp only [Rat.pow_succ,Rat.pow_zero]
        grind
      exact Rat.lt_of_mul_lt_mul_right hprod (Rat.le_of_lt hden)
    have hb := geometric_quartic_bound n q hqp hq1 hn10'
    grind only

/-- The exact inverse-cubic remainder converges in squared modulus, with a
single cutoff valid for every later n. -/
theorem remainder_small (t : Scalar) (ht : 1-t ≠ 0) (hmod : norm t < 1)
    (epsilon : Rat) (he : 0 < epsilon) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (remainder n t) < epsilon := by
  have hd := norm_denominator_positive t ht
  have htol : 0 < epsilon*norm (cubicDenominator t)/9 := by
    have hp := Rat.mul_pos he hd
    grind
  obtain ⟨N,hN⟩ := geometric_quartic_small (norm t) (epsilon*norm (cubicDenominator t)/9)
    (norm_nonneg t) hmod htol
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  have hi : 0 < (norm (cubicDenominator t))⁻¹ := Rat.inv_pos.mpr hd
  have hm := Rat.mul_lt_mul_of_pos_right h (show 0 < 9*(norm (cubicDenominator t))⁻¹ by exact Rat.mul_pos (by decide) hi)
  have hc : norm (cubicDenominator t)*(norm (cubicDenominator t))⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
  have hb := remainder_quartic_bound n t ht (Rat.le_of_lt hmod)
  clear hN h ht hmod htol hn hd hi he
  generalize (norm t)^n = A at hm hb
  generalize ((n : Rat)+2)^4 = B at hm hb
  have heq : epsilon*norm (cubicDenominator t)/9 * (9*(norm (cubicDenominator t))⁻¹) = epsilon := by grind
  have heq2 : A*(9*B)/norm (cubicDenominator t) = A*B*(9*(norm (cubicDenominator t))⁻¹) := by grind
  rw [heq] at hm
  rw [heq2] at hb
  grind only

/-- Exact native kernel convergence on its proved ball domain. -/
theorem native_ball_error_small (x y : NativeDatumPointGeometry.Point)
    (hx : NativeDatumKernelDomain.Ball x) (hy : NativeDatumKernelDomain.Ball y)
    (epsilon : Rat) (hepsilon : 0 < epsilon) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      norm (NativeJointGenericSentence.kernel (Index := Unit) NativeDatumPointGeometry.scalarOps false x y -
        partialSum n (NativeDatumKernelDomain.overlap x y)) < epsilon := by
  obtain ⟨N,hN⟩ := remainder_small (NativeDatumKernelDomain.overlap x y) (ball_base_nonzero x y hx hy)
    (NativeDatumKernelDomain.overlap_norm_lt_one x y hx hy) epsilon hepsilon
  refine ⟨N,fun n hn => ?_⟩
  rw [native_ball_kernel_remainder n x y hx hy]
  exact hN n hn

end Concise.NativeHyperbolicConvergence
