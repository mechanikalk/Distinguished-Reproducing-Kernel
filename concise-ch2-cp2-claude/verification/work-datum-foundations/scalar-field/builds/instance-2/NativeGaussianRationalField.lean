import NativeGaussianRational

/-! Field instances assembled solely from the concrete Gaussian-rational proofs.
The class fields below are conclusions, never assumptions about an input carrier. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeGaussianRational

def natValue (n : Nat) : Scalar := ofRat (n : Rat)
def intValue (n : Int) : Scalar := ofRat (n : Rat)
def power (a : Scalar) : Nat → Scalar
  | 0 => one
  | n+1 => mul (power a n) a

def zpower (a : Scalar) : Int → Scalar
  | .ofNat n => power a n
  | .negSucc n => inv (power a (n+1))

theorem ofRat_neg (r : Rat) : ofRat (-r) = neg (ofRat r) := by
  apply Scalar.ext <;> simp only [ofRat,neg] <;> grind

theorem intValue_neg (n : Int) : intValue (-n) = neg (intValue n) := by
  unfold intValue
  rw [Rat.intCast_neg,ofRat_neg]

theorem natValue_succ (n : Nat) : natValue (n+1) = add (natValue n) one := by
  apply Scalar.ext <;> simp only [natValue,ofRat,add,one] <;> grind

instance commRing : Lean.Grind.CommRing Scalar where
  add := add
  mul := mul
  neg := neg
  sub := sub
  natCast := ⟨natValue⟩
  ofNat := fun n => ⟨natValue n⟩
  nsmul := ⟨fun n a => mul (natValue n) a⟩
  npow := ⟨power⟩
  intCast := ⟨intValue⟩
  zsmul := ⟨fun n a => mul (intValue n) a⟩
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := by intro a; rfl
  pow_succ := by intros; rfl
  ofNat_succ := natValue_succ
  neg_add_cancel := neg_add
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := by
    intro n a
    change mul (intValue (-n)) a = neg (mul (intValue n) a)
    rw [intValue_neg,neg_mul]
  intCast_neg := intValue_neg
  mul_comm := mul_comm

theorem zpower_neg (a : Scalar) (n : Int) : zpower a (-n) = inv (zpower a n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact inv_one.symm
    | succ n => rfl
  | negSucc n => exact (inv_inv _).symm

instance field : Lean.Grind.Field Scalar where
  toCommRing := commRing
  inv := inv
  div := divide
  zpow := ⟨zpower⟩
  div_eq_mul_inv := by intros; rfl
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  zpow_zero := by intros; rfl
  zpow_succ := by intros; rfl
  zpow_neg := zpower_neg

instance : NatCast Scalar := ⟨natValue⟩
instance : IntCast Scalar := ⟨intValue⟩

theorem star_ofRat (r : Rat) : star (ofRat r) = ofRat r := by
  apply Scalar.ext <;> simp only [star,ofRat] <;> grind

theorem star_nat (n : Nat) : star (n : Scalar) = (n : Scalar) := star_ofRat _
theorem star_int (n : Int) : star (n : Scalar) = (n : Scalar) := star_ofRat _

theorem ofRat_add (r s : Rat) : ofRat (r+s) = ofRat r + ofRat s := by
  change ofRat (r+s) = add (ofRat r) (ofRat s)
  apply Scalar.ext <;> simp only [ofRat,add] <;> grind

theorem ofRat_mul (r s : Rat) : ofRat (r*s) = ofRat r * ofRat s := by
  change ofRat (r*s) = mul (ofRat r) (ofRat s)
  apply Scalar.ext <;> simp only [ofRat,mul] <;> grind

theorem ofRat_injective {r s : Rat} (h : ofRat r = ofRat s) : r = s := congrArg Scalar.re h

theorem cast_nat_ne_zero {n : Nat} (h : n ≠ 0) : (n : Scalar) ≠ 0 := by
  intro hz
  have hr := congrArg Scalar.re hz
  change (n : Rat) = 0 at hr
  exact h (Rat.natCast_eq_zero_iff.mp hr)

/-- The newly constructed field has characteristic zero. -/
instance characteristicZero : Lean.Grind.IsCharP Scalar 0 := Lean.Grind.IsCharP.mk' _ _
  (ofNat_eq_zero_iff := fun n => by
    change natValue n = zero ↔ n % 0 = 0
    rw [Nat.mod_zero]
    constructor
    · intro h
      have hr := congrArg Scalar.re h
      exact Rat.natCast_eq_zero_iff.mp hr
    · intro h; subst n; rfl)

theorem two_ne_zero : (2 : Scalar) ≠ 0 := cast_nat_ne_zero (n := 2) (by decide)
theorem half_doubles : (2 : Scalar) * (2 : Scalar)⁻¹ = 1 := mul_inv_cancel two_ne_zero

theorem inv_mul (a b : Scalar) : (a*b)⁻¹ = a⁻¹*b⁻¹ := Lean.Grind.Field.inv_mul a b

theorem star_div (a b : Scalar) : star (a/b) = star a / star b := by
  change star (mul a (inv b)) = mul (star a) (inv (star b))
  rw [star_mul,star_inv]

end Concise.NativeGaussianRational
