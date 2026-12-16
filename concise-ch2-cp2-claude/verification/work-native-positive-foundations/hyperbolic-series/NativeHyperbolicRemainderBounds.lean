import NativeHyperbolicSeries

/-! Squared-norm control of the exact hyperbolic remainder. All bounds are
rational and finite; no convergence, completeness or positive-kernel premise
is used. The norm is the existing squared complex modulus. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeHyperbolicRemainderBounds
open NativeGaussianRational (Scalar ofRat norm norm_nonneg square_nonneg)
open NativeHyperbolicSeries
open Lean.Grind.Semiring

theorem norm_one : norm (1 : Scalar) = 1 := by
  change (1 : Rat)*1+0*0=1
  grind

theorem norm_zero : norm (0 : Scalar) = 0 := by
  change (0 : Rat)*0+0*0=0
  grind

theorem norm_mul (a b : Scalar) : norm (a*b) = norm a * norm b :=
  NativeGaussianRational.norm_mul a b

theorem norm_neg (a : Scalar) : norm (-a) = norm a := NativeGaussianRational.norm_neg a

theorem norm_ofRat (a : Rat) : norm (ofRat a) = a^2 := by
  simp only [norm,ofRat,Rat.pow_succ,Rat.pow_zero]
  grind

theorem norm_pow (a : Scalar) (n : Nat) : norm (a^n) = (norm a)^n := by
  induction n with
  | zero => simp only [pow_zero,norm_one]
  | succ n ih => rw [pow_succ,norm_mul,ih,Rat.pow_succ]

theorem norm_inv (a : Scalar) : norm a⁻¹ = (norm a)⁻¹ := by
  by_cases ha : a=0
  · subst a
    have hz : (0 : Scalar)⁻¹=0 := NativeGaussianRational.inv_zero
    rw [hz,norm_zero,Rat.inv_zero]
  · have hm : a*a⁻¹=1 := NativeGaussianRational.mul_inv_cancel ha
    have hn := congrArg norm hm
    rw [norm_mul,norm_one] at hn
    have hz := NativeGaussianRational.norm_ne_zero ha
    grind

theorem norm_div (a b : Scalar) : norm (a/b) = norm a / norm b := by
  change norm (a*b⁻¹) = _
  rw [norm_mul,norm_inv]
  rfl

theorem norm_three_le (a b c : Scalar) : norm (a+b+c) ≤ 3*(norm a+norm b+norm c) := by
  have habr := square_nonneg (a.re-b.re)
  have hacr := square_nonneg (a.re-c.re)
  have hbcr := square_nonneg (b.re-c.re)
  have habi := square_nonneg (a.im-b.im)
  have haci := square_nonneg (a.im-c.im)
  have hbci := square_nonneg (b.im-c.im)
  change norm (NativeGaussianRational.add (NativeGaussianRational.add a b) c) ≤ _
  simp only [norm,NativeGaussianRational.add]
  grind

theorem ofRat_half (q : Rat) : ofRat (q/2) = ofRat q / (2 : Scalar) := by
  have h : (2 : Scalar)*ofRat (q/2)=ofRat q := by
    apply Scalar.ext
    · change 2*(q/2)-0*0=q
      grind
    · change 2*0+0*(q/2)=0
      grind
  grind

def middleCoefficient (n : Nat) : Rat := (n : Rat)*((n : Rat)+2)
def lastCoefficient (n : Nat) : Rat := (n : Rat)*((n : Rat)+1)/2

theorem remainderPolynomial_real_coefficients (n : Nat) (t : Scalar) :
    remainderPolynomial n t =
      ofRat (coefficientRat n) + -(ofRat (middleCoefficient n)*t) + ofRat (lastCoefficient n)*t^2 := by
  have hb : ofRat (middleCoefficient n) = (n : Scalar)*((n : Scalar)+2) := by
    unfold middleCoefficient
    rw [NativeGaussianRational.ofRat_mul,NativeGaussianRational.ofRat_add]
    rfl
  have hc : ofRat (lastCoefficient n) = (n : Scalar)*((n : Scalar)+1)/2 := by
    unfold lastCoefficient
    rw [ofRat_half,NativeGaussianRational.ofRat_mul,NativeGaussianRational.ofRat_add]
    rfl
  rw [hb,hc]
  rfl

def polynomialBound (n : Nat) (r : Rat) : Rat :=
  3*((coefficientRat n)^2 + (middleCoefficient n)^2*r + (lastCoefficient n)^2*r^2)

theorem remainderPolynomial_norm_le (n : Nat) (t : Scalar) :
    norm (remainderPolynomial n t) ≤ polynomialBound n (norm t) := by
  rw [remainderPolynomial_real_coefficients]
  have h := norm_three_le (ofRat (coefficientRat n)) (-(ofRat (middleCoefficient n)*t))
    (ofRat (lastCoefficient n)*t^2)
  simpa only [norm_neg,norm_mul,norm_ofRat,norm_pow,polynomialBound] using h

theorem exact_remainder_norm (n : Nat) (t : Scalar) :
    norm (remainder n t) = (norm t)^n * norm (remainderPolynomial n t) / norm (cubicDenominator t) := by
  simp only [remainder,norm_div,norm_mul,norm_pow]

theorem norm_denominator_positive (t : Scalar) (ht : 1-t ≠ 0) : 0 < norm (cubicDenominator t) := by
  have hz := NativeGaussianRational.norm_ne_zero (cubicDenominator_nonzero t ht)
  have hn := norm_nonneg (cubicDenominator t)
  grind

theorem remainder_norm_bound (n : Nat) (t : Scalar) (ht : 1-t ≠ 0) :
    norm (remainder n t) ≤ (norm t)^n * polynomialBound n (norm t) / norm (cubicDenominator t) := by
  rw [exact_remainder_norm]
  have hd : 0 ≤ (norm (cubicDenominator t))⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr (norm_denominator_positive t ht))
  have h := Rat.mul_le_mul_of_nonneg_left (remainderPolynomial_norm_le n t)
    (Rat.pow_nonneg (norm_nonneg t) (n := n))
  exact Rat.mul_le_mul_of_nonneg_right h hd

/-- Uniform coefficient bound for every squared modulus in [0,1]. -/
theorem polynomialBound_le (n : Nat) (r : Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    polynomialBound n r ≤ 9*((n : Rat)+2)^4 := by
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hn2 := square_nonneg (n : Rat)
  have ha0 : 0 ≤ coefficientRat n := Rat.le_of_lt (coefficientRat_positive n)
  have hb0 : 0 ≤ middleCoefficient n := Rat.mul_nonneg hn (by grind)
  have hc0 : 0 ≤ lastCoefficient n := by unfold lastCoefficient; grind
  have ha : coefficientRat n ≤ ((n : Rat)+2)^2 := by
    simp only [coefficientRat,Rat.pow_succ,Rat.pow_zero]
    grind
  have hb : middleCoefficient n ≤ ((n : Rat)+2)^2 := by
    simp only [middleCoefficient,Rat.pow_succ,Rat.pow_zero]
    grind
  have hc : lastCoefficient n ≤ ((n : Rat)+2)^2 := by
    simp only [lastCoefficient,Rat.pow_succ,Rat.pow_zero]
    grind
  have hs (a : Rat) (h0 : 0 ≤ a) (h : a ≤ ((n : Rat)+2)^2) : a^2 ≤ ((n : Rat)+2)^4 := by
    have hd : 0 ≤ ((n : Rat)+2)^2-a := by grind
    have hp : 0 ≤ ((n : Rat)+2)^2+a := by grind
    have hm := Rat.mul_nonneg hd hp
    simp only [Rat.pow_succ,Rat.pow_zero] at *
    grind
  have has := hs _ ha0 ha
  have hbs := hs _ hb0 hb
  have hcs := hs _ hc0 hc
  have hr2 : r^2 ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_left hr1 hr0
    simp only [Rat.pow_succ,Rat.pow_zero]
    grind
  have hbscaled := Rat.mul_le_mul_of_nonneg_left hr1 (Rat.pow_nonneg hb0 (n := 2))
  have hcscaled := Rat.mul_le_mul_of_nonneg_left hr2 (Rat.pow_nonneg hc0 (n := 2))
  unfold polynomialBound
  grind

/-- Explicit polynomial-times-geometric bound; this is not yet a limit theorem. -/
theorem remainder_quartic_bound (n : Nat) (t : Scalar) (ht : 1-t ≠ 0) (hr : norm t ≤ 1) :
    norm (remainder n t) ≤ (norm t)^n * (9*((n : Rat)+2)^4) / norm (cubicDenominator t) := by
  have h := remainder_norm_bound n t ht
  have hpoly := polynomialBound_le n (norm t) (norm_nonneg t) hr
  have hm := Rat.mul_le_mul_of_nonneg_left hpoly (Rat.pow_nonneg (norm_nonneg t) (n := n))
  have hd := Rat.le_of_lt (Rat.inv_pos.mpr (norm_denominator_positive t ht))
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right hm hd)

theorem native_ball_error_bound (n : Nat) (x y : NativeDatumPointGeometry.Point)
    (hx : NativeDatumKernelDomain.Ball x) (hy : NativeDatumKernelDomain.Ball y) :
    norm (NativeJointGenericSentence.kernel (Index := Unit) NativeDatumPointGeometry.scalarOps false x y -
      partialSum n (NativeDatumKernelDomain.overlap x y)) ≤
      (norm (NativeDatumKernelDomain.overlap x y))^n * (9*((n : Rat)+2)^4) /
        norm (cubicDenominator (NativeDatumKernelDomain.overlap x y)) := by
  rw [native_ball_kernel_remainder n x y hx hy]
  exact remainder_quartic_bound n _ (ball_base_nonzero x y hx hy)
    (Rat.le_of_lt (NativeDatumKernelDomain.overlap_norm_lt_one x y hx hy))

end Concise.NativeHyperbolicRemainderBounds
