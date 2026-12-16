import NativeDatumPointGeometry

/-! Denominator validity proved from the actual Gaussian-rational ball domain.
The determinant identity gives compact Cauchy-Schwarz. Neither a generic
nonzero-denominator premise nor positivity of an indefinite form is assumed. -/
namespace Concise.NativeDatumKernelDomain
open NativeGaussianRational NativeDatumPointGeometry

def realNorm (x : Point) : Rat := norm x.1 + norm x.2

def overlap (x y : Point) : Scalar := add (mul x.1 (star y.1)) (mul x.2 (star y.2))
def compactBase (x y : Point) : Scalar := add one (overlap x y)
def hyperbolicBase (x y : Point) : Scalar := add one (neg (overlap x y))
def Ball (x : Point) : Prop := realNorm x < 1

theorem realNorm_nonnegative (x : Point) : 0 ≤ realNorm x :=
  Rat.add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem overlap_self (x : Point) : overlap x x = ofRat (realNorm x) := by
  apply Scalar.ext <;> simp only [overlap,realNorm,ofRat,norm,add,mul,star] <;> grind

theorem pointNorm_eq_realNorm (x : Point) : pointNorm x = ofRat (realNorm x) := by
  apply Scalar.ext <;> simp only [pointNorm,pairing,realNorm,ofRat,norm,add,mul,star] <;> grind

/-- Exact two-coordinate Hermitian determinant identity, without division. -/
theorem determinant_identity (x y : Point) :
    norm (overlap x y) + norm (determinant x y) = realNorm x * realNorm y := by
  simp only [norm,overlap,determinant,realNorm,add,mul,neg,star]
  grind

theorem cauchy_schwarz (x y : Point) : norm (overlap x y) ≤ realNorm x * realNorm y := by
  have h := determinant_identity x y
  have hd := norm_nonneg (determinant x y)
  grind

theorem ball_norm_product_lt_one (x y : Point) (hx : Ball x) (hy : Ball y) :
    realNorm x * realNorm y < 1 := by
  have hle := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hy) (realNorm_nonnegative x)
  have hprod : realNorm x * realNorm y ≤ realNorm x := by
    simpa only [Rat.mul_one] using hle
  have hxn : realNorm x < 1 := hx
  grind

theorem overlap_norm_lt_one (x y : Point) (hx : Ball x) (hy : Ball y) :
    norm (overlap x y) < 1 := by
  have hcs := cauchy_schwarz x y
  have hp := ball_norm_product_lt_one x y hx hy
  grind

theorem norm_one : norm one = 1 := by simp only [norm,one]; grind

theorem hyperbolic_base_nonzero (x y : Point) (hx : Ball x) (hy : Ball y) :
    hyperbolicBase x y ≠ zero := by
  intro h
  have ho : overlap x y = one := by
    calc
      overlap x y = add zero (overlap x y) := (zero_add _).symm
      _ = add (add one (neg (overlap x y))) (overlap x y) :=
        congrArg (fun a => add a (overlap x y)) h.symm
      _ = one := by rw [add_assoc,neg_add,add_zero]
  have hn := overlap_norm_lt_one x y hx hy
  rw [ho,norm_one] at hn
  exact Rat.lt_irrefl hn

theorem compact_diagonal_nonzero (x : Point) : compactBase x x ≠ zero := by
  intro h
  have hr := congrArg Scalar.re h
  unfold compactBase at hr
  rw [overlap_self] at hr
  have hn := realNorm_nonnegative x
  simp only [add,one,ofRat,zero] at hr
  grind

def cube (a : Scalar) : Scalar := mul (mul a a) a

theorem cube_nonzero {a : Scalar} (ha : a ≠ zero) : cube a ≠ zero := by
  intro h
  have hmul : mul a a ≠ zero := fun hh => (mul_eq_zero_iff a a).mp hh |>.elim ha ha
  exact (mul_eq_zero_iff (mul a a) a).mp h |>.elim hmul ha

theorem hyperbolic_denominator_nonzero (x y : Point) (hx : Ball x) (hy : Ball y) :
    cube (hyperbolicBase x y) ≠ zero :=
  cube_nonzero (hyperbolic_base_nonzero x y hx hy)

theorem compact_diagonal_kernel_nonzero (x : Point) : cube (compactBase x x) ≠ zero :=
  cube_nonzero (compact_diagonal_nonzero x)

theorem origin_in_ball : Ball origin := by
  change norm zero + norm zero < 1
  simp only [norm,zero]
  grind

/-- The actual native hyperbolic kernel now cancels its cubic denominator
on the derived ball domain, with the genuine constructed inverse. -/
theorem native_kernel_denominator_cancels (x y : Point) (hx : Ball x) (hy : Ball y) :
    mul (cube (hyperbolicBase x y))
      (NativeJointGenericSentence.kernel (Index := Unit) scalarOps false x y) = one :=
  mul_inv_cancel (hyperbolic_denominator_nonzero x y hx hy)

end Concise.NativeDatumKernelDomain
