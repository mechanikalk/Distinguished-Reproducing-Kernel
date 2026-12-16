import Init.Grind.Ordered.Rat

/-! Concrete Gaussian rationals, using Lean's normalized constructive Rat.
Every algebraic law below is proved for the defined operations. No field,
positivity, anisotropy, inverse or geometric structure is assumed as input.
This construction is not a completion to the complex numbers or a uniqueness
claim about the scalar carrier selected by an arbitrary encoded datum. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeGaussianRational

structure Scalar where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

@[ext] theorem Scalar.ext {a b : Scalar} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; cases hr; cases hi; rfl

def zero : Scalar := ⟨0,0⟩
def one : Scalar := ⟨1,0⟩
def imag : Scalar := ⟨0,1⟩
def ofRat (r : Rat) : Scalar := ⟨r,0⟩
def neg (a : Scalar) : Scalar := ⟨-a.re,-a.im⟩
def add (a b : Scalar) : Scalar := ⟨a.re+b.re,a.im+b.im⟩
def mul (a b : Scalar) : Scalar := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def star (a : Scalar) : Scalar := ⟨a.re,-a.im⟩
def norm (a : Scalar) : Rat := a.re*a.re+a.im*a.im

def inv (a : Scalar) : Scalar := ⟨a.re*(norm a)⁻¹,-a.im*(norm a)⁻¹⟩
def sub (a b : Scalar) : Scalar := add a (neg b)
def divide (a b : Scalar) : Scalar := mul a (inv b)

theorem zero_ne_one : zero ≠ one := by decide

theorem add_assoc (a b c : Scalar) : add (add a b) c = add a (add b c) := by
  apply Scalar.ext <;> simp only [add] <;> grind

theorem add_comm (a b : Scalar) : add a b = add b a := by
  apply Scalar.ext <;> simp only [add] <;> grind

theorem zero_add (a : Scalar) : add zero a = a := by
  apply Scalar.ext <;> simp only [add,zero] <;> grind

theorem add_zero (a : Scalar) : add a zero = a := by
  rw [add_comm,zero_add]

theorem neg_add (a : Scalar) : add (neg a) a = zero := by
  apply Scalar.ext <;> simp only [add,neg,zero] <;> grind

theorem add_neg (a : Scalar) : add a (neg a) = zero := by rw [add_comm,neg_add]

theorem neg_neg (a : Scalar) : neg (neg a) = a := by
  apply Scalar.ext <;> simp [neg]

theorem neg_zero : neg zero = zero := by decide

theorem neg_mul (a b : Scalar) : mul (neg a) b = neg (mul a b) := by
  apply Scalar.ext <;> simp only [mul,neg] <;> grind

theorem mul_assoc (a b c : Scalar) : mul (mul a b) c = mul a (mul b c) := by
  apply Scalar.ext <;> simp only [mul] <;> grind

theorem mul_comm (a b : Scalar) : mul a b = mul b a := by
  apply Scalar.ext <;> simp only [mul] <;> grind

theorem one_mul (a : Scalar) : mul one a = a := by
  apply Scalar.ext <;> simp only [mul,one] <;> grind

theorem mul_one (a : Scalar) : mul a one = a := by rw [mul_comm,one_mul]

theorem zero_mul (a : Scalar) : mul zero a = zero := by
  apply Scalar.ext <;> simp only [mul,zero] <;> grind

theorem mul_zero (a : Scalar) : mul a zero = zero := by rw [mul_comm,zero_mul]

theorem mul_add (a b c : Scalar) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply Scalar.ext <;> simp only [mul,add] <;> grind

theorem add_mul (a b c : Scalar) : mul (add a b) c = add (mul a c) (mul b c) := by
  apply Scalar.ext <;> simp only [mul,add] <;> grind

theorem star_involutive (a : Scalar) : star (star a) = a := by
  apply Scalar.ext <;> simp [star]

theorem star_zero : star zero = zero := by decide

theorem star_one : star one = one := by decide

theorem star_imag : star imag = neg imag := by decide

theorem imag_square : mul imag imag = neg one := by
  apply Scalar.ext <;> simp only [mul,imag,neg,one] <;> grind

theorem star_neg (a : Scalar) : star (neg a) = neg (star a) := by
  apply Scalar.ext <;> rfl

theorem star_add (a b : Scalar) : star (add a b) = add (star a) (star b) := by
  apply Scalar.ext <;> simp only [star,add] <;> grind

theorem star_mul (a b : Scalar) : star (mul a b) = mul (star a) (star b) := by
  apply Scalar.ext <;> simp only [star,mul] <;> grind

theorem norm_star (a : Scalar) : norm (star a) = norm a := by
  simp only [norm,star]; grind

theorem norm_neg (a : Scalar) : norm (neg a) = norm a := by
  simp only [norm,neg]; grind

theorem norm_mul (a b : Scalar) : norm (mul a b) = norm a * norm b := by
  simp only [norm,mul]; grind

theorem star_mul_self (a : Scalar) : mul (star a) a = ofRat (norm a) := by
  apply Scalar.ext <;> simp only [mul,star,ofRat,norm] <;> grind

theorem square_nonneg (a : Rat) : 0 ≤ a*a := by
  simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using (Lean.Grind.OrderedRing.sq_nonneg (a := a))

theorem norm_nonneg (a : Scalar) : 0 ≤ norm a :=
  Rat.add_nonneg (square_nonneg a.re) (square_nonneg a.im)

theorem norm_eq_zero_iff (a : Scalar) : norm a = 0 ↔ a = zero := by
  constructor
  · intro h
    have hr := square_nonneg a.re
    have hi := square_nonneg a.im
    have hre : a.re*a.re = 0 := by unfold norm at h; grind
    have him : a.im*a.im = 0 := by unfold norm at h; grind
    apply Scalar.ext
    · exact (Rat.mul_eq_zero.mp hre).elim id id
    · exact (Rat.mul_eq_zero.mp him).elim id id
  · intro h; subst a; simp only [norm,zero]; grind

theorem norm_ne_zero {a : Scalar} (h : a ≠ zero) : norm a ≠ 0 :=
  fun hz => h ((norm_eq_zero_iff a).mp hz)

theorem inv_zero : inv zero = zero := by
  apply Scalar.ext <;> simp only [inv,zero,norm] <;> grind

theorem mul_inv_cancel {a : Scalar} (h : a ≠ zero) : mul a (inv a) = one := by
  have hn := Rat.mul_inv_cancel (norm a) (norm_ne_zero h)
  apply Scalar.ext <;> simp only [mul,inv,one,norm] at * <;> grind

theorem inv_mul_cancel {a : Scalar} (h : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm,mul_inv_cancel h]

theorem inverse_unique {a b : Scalar} (h : mul a b = one) : b = inv a := by
  have ha : a ≠ zero := by
    intro hz
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  calc
    b = mul one b := (one_mul b).symm
    _ = mul (mul (inv a) a) b := by rw [inv_mul_cancel ha]
    _ = mul (inv a) (mul a b) := mul_assoc _ _ _
    _ = inv a := by rw [h,mul_one]

theorem inv_one : inv one = one := (inverse_unique (mul_one one)).symm

theorem inv_inv (a : Scalar) : inv (inv a) = a := by
  by_cases h : a = zero
  · rw [h,inv_zero,inv_zero]
  · exact (inverse_unique (inv_mul_cancel h)).symm

theorem star_inv (a : Scalar) : star (inv a) = inv (star a) := by
  apply Scalar.ext <;> simp only [inv,norm_star,star] <;> grind

theorem mul_eq_zero_iff (a b : Scalar) : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    by_cases ha : a = zero
    · exact Or.inl ha
    · apply Or.inr
      have hh := congrArg (mul (inv a)) h
      rw [← mul_assoc,inv_mul_cancel ha,one_mul,mul_zero] at hh
      exact hh
  · intro h
    cases h with
    | inl ha => rw [ha,zero_mul]
    | inr hb => rw [hb,mul_zero]

/-- Positive two-coordinate Hermitian anisotropy, proved for this carrier. -/
theorem anisotropy (a b : Scalar)
    (h : add (mul (star a) a) (mul (star b) b) = zero) : a = zero ∧ b = zero := by
  have hr := congrArg Scalar.re h
  rw [star_mul_self,star_mul_self] at hr
  change norm a + norm b = 0 at hr
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have na : norm a = 0 := by grind
  have nb : norm b = 0 := by grind
  exact ⟨(norm_eq_zero_iff a).mp na,(norm_eq_zero_iff b).mp nb⟩

end Concise.NativeGaussianRational
