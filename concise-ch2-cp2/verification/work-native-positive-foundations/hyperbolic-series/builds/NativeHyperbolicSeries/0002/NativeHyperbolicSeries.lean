import NativeGaussianRationalField
import NativeDatumKernelDomain

/-! Exact finite inverse-cubic expansion over the constructed Gaussian field.
The coefficients and remainder are calculated, not supplied as a series,
positivity or completeness premise. The final identity uses the unchanged
native hyperbolic kernel and its already proved ball denominator. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeHyperbolicSeries
open NativeGaussianRational (Scalar ofRat)
open Lean.Grind.Semiring

/-- The rational triangular coefficient C(n+2,2). -/
def coefficientRat (n : Nat) : Rat := ((n : Rat)+1)*((n : Rat)+2)/2
abbrev realCoeff := coefficientRat

def coefficient (n : Nat) : Scalar := ofRat (coefficientRat n)
abbrev coeff := coefficient

theorem coefficientRat_positive (n : Nat) : 0 < coefficientRat n := by
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hp : (0 : Rat) < ((n : Rat)+1)*((n : Rat)+2) := Rat.mul_pos (by grind) (by grind)
  unfold coefficientRat
  grind

theorem coefficientRat_nonzero (n : Nat) : coefficientRat n ≠ 0 := by
  have h := coefficientRat_positive n
  grind

theorem coefficient_nonzero (n : Nat) : coefficient n ≠ 0 := by
  intro h
  have hr := congrArg Scalar.re h
  exact coefficientRat_nonzero n hr

theorem coefficient_double (n : Nat) :
    2 * coefficient n = ((n : Scalar)+1)*((n : Scalar)+2) := by
  apply Scalar.ext
  · change 2 * (((n : Rat)+1)*((n : Rat)+2)/2) - 0*0 =
      ((n : Rat)+1)*((n : Rat)+2) - (0+0)*(0+0)
    grind
  · change 2*0 + 0*(((n : Rat)+1)*((n : Rat)+2)/2) =
      ((n : Rat)+1)*(0+0)+(0+0)*((n : Rat)+2)
    grind

theorem coefficient_formula (n : Nat) :
    coefficient n = ((n : Scalar)+1)*((n : Scalar)+2)/2 := by
  have h := coefficient_double n
  grind

theorem coefficient_zero : coefficient 0 = 1 := by
  rw [coefficient_formula]
  change ((0 : Scalar)+1)*(0+2)/2=1
  grind

theorem coefficient_succ (n : Nat) :
    coefficient (n+1) = coefficient n + (n : Scalar) + 2 := by
  rw [coefficient_formula,coefficient_formula,natCast_succ]
  grind

/-- Pascal's finite recursion, used only to identify the computed coefficients. -/
def choose : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => choose n k + choose n (k+1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change choose n 0 + choose n 1 = n+1
    rw [choose_zero,ih]
    omega

theorem choose_two_step (n : Nat) : choose (n+3) 2 = choose (n+2) 2 + n + 2 := by
  change choose (n+2) 1 + choose (n+2) 2 = _
  rw [choose_one]
  omega

theorem coefficient_binomial (n : Nat) : (choose (n+2) 2 : Scalar) = coefficient n := by
  induction n with
  | zero => change (1 : Scalar) = coefficient 0; rw [coefficient_zero]
  | succ n ih =>
    rw [show n+1+2=n+3 by omega,choose_two_step,natCast_add,natCast_add,ih,coefficient_succ]
    rfl

/-- Sum over precisely k < n. -/
def partialSum : Nat → Scalar → Scalar
  | 0,_ => 0
  | n+1,t => partialSum n t + coefficient n * t^n

def remainderPolynomial (n : Nat) (t : Scalar) : Scalar :=
  coefficient n - (n : Scalar)*((n : Scalar)+2)*t + (n : Scalar)*((n : Scalar)+1)/2*t^2

/-- Exact finite Taylor identity; valid for every scalar, including t=1. -/
theorem finite_identity (n : Nat) (t : Scalar) :
    (1-t)^3 * partialSum n t = 1 - t^n * remainderPolynomial n t := by
  induction n with
  | zero =>
    simp only [partialSum,remainderPolynomial,coefficient_zero,natCast_zero,pow_zero]
    grind
  | succ n ih =>
    rw [partialSum,pow_succ]
    have hc := coefficient_double n
    have hc' := coefficient_double (n+1)
    simp only [natCast_succ] at hc'
    simp only [remainderPolynomial] at ih ⊢
    simp only [natCast_succ]
    grind

def cubicDenominator (t : Scalar) : Scalar := (1-t)^3

def remainder (n : Nat) (t : Scalar) : Scalar :=
  t^n * remainderPolynomial n t / cubicDenominator t

theorem cubicDenominator_nonzero (t : Scalar) (ht : 1-t ≠ 0) : cubicDenominator t ≠ 0 := by
  have h : (1-t)*(1-t)*(1-t) ≠ 0 := by
    intro hz
    have hh := NativeGaussianRational.mul_eq_zero_iff ((1-t)*(1-t)) (1-t)
    have h2 := NativeGaussianRational.mul_eq_zero_iff (1-t) (1-t)
    change ((1-t)*(1-t))*(1-t)=0 at hz
    exact (hh.mp hz).elim (fun h => (h2.mp h).elim ht ht) ht
  simpa only [cubicDenominator,pow_succ,pow_zero,one_mul] using h

/-- The exact error against the genuine field inverse; no limit is asserted. -/
theorem inverse_cubic_remainder (n : Nat) (t : Scalar) (ht : 1-t ≠ 0) :
    (cubicDenominator t)⁻¹ - partialSum n t = remainder n t := by
  have hfinite := finite_identity n t
  have hcancel : cubicDenominator t * (cubicDenominator t)⁻¹ = 1 :=
    NativeGaussianRational.mul_inv_cancel (cubicDenominator_nonzero t ht)
  change cubicDenominator t * partialSum n t = 1-t^n*remainderPolynomial n t at hfinite
  unfold remainder
  grind

theorem ball_base_nonzero (x y : NativeDatumPointGeometry.Point)
    (hx : NativeDatumKernelDomain.Ball x) (hy : NativeDatumKernelDomain.Ball y) :
    1 - NativeDatumKernelDomain.overlap x y ≠ 0 :=
  NativeDatumKernelDomain.hyperbolic_base_nonzero x y hx hy

theorem native_kernel_eq_inverse (x y : NativeDatumPointGeometry.Point) :
    NativeJointGenericSentence.kernel (Index := Unit) NativeDatumPointGeometry.scalarOps false x y =
      (cubicDenominator (NativeDatumKernelDomain.overlap x y))⁻¹ := by
  change NativeGaussianRational.inv
    (NativeGaussianRational.mul (NativeGaussianRational.mul
      (1-NativeDatumKernelDomain.overlap x y) (1-NativeDatumKernelDomain.overlap x y))
      (1-NativeDatumKernelDomain.overlap x y)) = _
  congr 1
  simp only [cubicDenominator,pow_succ,pow_zero]
  change (1-NativeDatumKernelDomain.overlap x y)*(1-NativeDatumKernelDomain.overlap x y)*(1-NativeDatumKernelDomain.overlap x y) =
    1*(1-NativeDatumKernelDomain.overlap x y)*(1-NativeDatumKernelDomain.overlap x y)*(1-NativeDatumKernelDomain.overlap x y)
  grind

/-- Exact remainder for the unchanged native hyperbolic kernel on its ball. -/
theorem native_ball_kernel_remainder (n : Nat) (x y : NativeDatumPointGeometry.Point)
    (hx : NativeDatumKernelDomain.Ball x) (hy : NativeDatumKernelDomain.Ball y) :
    NativeJointGenericSentence.kernel (Index := Unit) NativeDatumPointGeometry.scalarOps false x y -
      partialSum n (NativeDatumKernelDomain.overlap x y) =
      remainder n (NativeDatumKernelDomain.overlap x y) := by
  rw [native_kernel_eq_inverse]
  exact inverse_cubic_remainder n _ (ball_base_nonzero x y hx hy)

end Concise.NativeHyperbolicSeries
