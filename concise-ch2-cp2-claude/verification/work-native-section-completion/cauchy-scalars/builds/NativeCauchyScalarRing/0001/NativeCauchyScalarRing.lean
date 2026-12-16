import NativeCauchyScalarQuotient

/-! Ring notation, powers and integer casts for the actual Cauchy quotient.
All class fields are discharged by the quotient's proved laws. This module
asserts neither inverses nor completeness. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyScalars

def sub (a b : CompletedScalar) : CompletedScalar := add a (neg b)
def natValue (n : Nat) : CompletedScalar := embed (n : NativeGaussianRational.Scalar)
def intValue (n : Int) : CompletedScalar := embed (n : NativeGaussianRational.Scalar)
def power (a : CompletedScalar) : Nat → CompletedScalar
  | 0 => one
  | n+1 => mul (power a n) a

theorem natValue_succ (n : Nat) : natValue (n+1)=add (natValue n) one := by
  exact congrArg embed (NativeGaussianRational.natValue_succ n)

theorem intValue_neg (n : Int) : intValue (-n)=neg (intValue n) := by
  exact congrArg embed (NativeGaussianRational.intValue_neg n)

theorem neg_mul (a b : CompletedScalar) : mul (neg a) b=neg (mul a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  change -a.values n*b.values n= -(a.values n*b.values n)
  grind

instance commRing : Lean.Grind.CommRing CompletedScalar where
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
    change mul (intValue (-n)) a=neg (mul (intValue n) a)
    rw [intValue_neg,neg_mul]
  intCast_neg := intValue_neg
  mul_comm := mul_comm

instance : NatCast CompletedScalar := ⟨natValue⟩
instance : IntCast CompletedScalar := ⟨intValue⟩

theorem star_nat (n : Nat) : star (n : CompletedScalar)=(n : CompletedScalar) :=
  congrArg embed (NativeGaussianRational.star_nat n)

theorem star_int (n : Int) : star (n : CompletedScalar)=(n : CompletedScalar) :=
  congrArg embed (NativeGaussianRational.star_int n)

theorem cast_nat_ne_zero {n : Nat} (h : n ≠ 0) : (n : CompletedScalar) ≠ 0 := by
  intro hz
  exact NativeGaussianRational.cast_nat_ne_zero h (embed_injective hz)

instance characteristicZero : Lean.Grind.IsCharP CompletedScalar 0 := Lean.Grind.IsCharP.mk' _ _
  (ofNat_eq_zero_iff := fun n => by
    change natValue n=zero ↔ n % 0=0
    rw [Nat.mod_zero]
    constructor
    · intro h
      have h' := embed_injective h
      have hr := congrArg NativeGaussianRational.Scalar.re h'
      exact Rat.natCast_eq_zero_iff.mp hr
    · intro h; subst n; rfl)

theorem two_ne_zero : (2 : CompletedScalar) ≠ 0 := cast_nat_ne_zero (n := 2) (by decide)

theorem embed_power (a : NativeGaussianRational.Scalar) (n : Nat) :
    embed (a^n)=(embed a)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change embed (a^n*a)=mul ((embed a)^n) (embed a)
    rw [embed_mul,ih]

end Concise.NativeCauchyScalars
