import NativeJointOperatorReflectionQuotient
import Init.Grind.Ring.Basic

/-! Ring infrastructure is constructed from proved point-action laws.
No complex interpretation, field axiom, inverse operation, or Mathlib import. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeScalarOperatorRing
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

abbrev Scalar := NativeJointOperatorScalarsQuotient.Scalar G J

def additiveGroup : PointGroup (Scalar G J) where
  zero := NativeJointOperatorScalarsQuotient.zero G J
  neg := NativeJointOperatorScalarsQuotient.neg G J
  add := NativeJointOperatorScalarsQuotient.add G J
  add_assoc := NativeJointOperatorScalarsQuotient.add_assoc G J
  add_comm := NativeJointOperatorScalarsQuotient.add_comm G J
  zero_add := NativeJointOperatorScalarsQuotient.zero_add G J
  neg_add := NativeJointOperatorScalarsQuotient.neg_add G J

def natValue : Nat → Scalar G J
  | 0 => NativeJointOperatorScalarsQuotient.zero G J
  | n + 1 => NativeJointOperatorScalarsQuotient.add G J (natValue n) (NativeJointOperatorScalarsQuotient.one G J)

def intValue : Int → Scalar G J
  | .ofNat n => natValue G J n
  | .negSucc n => NativeJointOperatorScalarsQuotient.neg G J (natValue G J (n+1))

def power (a : Scalar G J) : Nat → Scalar G J
  | 0 => NativeJointOperatorScalarsQuotient.one G J
  | n + 1 => NativeJointOperatorScalarsQuotient.mul G J (power a n) a

theorem neg_mul (a b : Scalar G J) :
    NativeJointOperatorScalarsQuotient.mul G J (NativeJointOperatorScalarsQuotient.neg G J a) b = NativeJointOperatorScalarsQuotient.neg G J (NativeJointOperatorScalarsQuotient.mul G J a b) :=
  (additiveGroup G J).additive_neg (fun x y => NativeJointOperatorScalarsQuotient.add_mul G J x y b) a

theorem intValue_neg (n : Int) :
    intValue G J (-n) = NativeJointOperatorScalarsQuotient.neg G J (intValue G J n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact (additiveGroup G J).neg_zero.symm
    | succ n => rfl
  | negSucc n => exact ((additiveGroup G J).neg_neg _).symm

instance commRing : Lean.Grind.CommRing (Scalar G J) where
  add := NativeJointOperatorScalarsQuotient.add G J
  mul := NativeJointOperatorScalarsQuotient.mul G J
  neg := NativeJointOperatorScalarsQuotient.neg G J
  sub := fun a b => NativeJointOperatorScalarsQuotient.add G J a (NativeJointOperatorScalarsQuotient.neg G J b)
  natCast := ⟨natValue G J⟩
  ofNat := fun n => ⟨natValue G J n⟩
  nsmul := ⟨fun n a => NativeJointOperatorScalarsQuotient.mul G J (natValue G J n) a⟩
  npow := ⟨power G J⟩
  intCast := ⟨intValue G J⟩
  zsmul := ⟨fun n a => NativeJointOperatorScalarsQuotient.mul G J (intValue G J n) a⟩
  add_zero := NativeJointOperatorScalarsQuotient.add_zero G J
  add_comm := NativeJointOperatorScalarsQuotient.add_comm G J
  add_assoc := NativeJointOperatorScalarsQuotient.add_assoc G J
  mul_assoc := NativeJointOperatorScalarsQuotient.mul_assoc G J
  mul_one := by intro a; change NativeJointOperatorScalarsQuotient.mul G J a (NativeJointOperatorScalarsQuotient.add G J (NativeJointOperatorScalarsQuotient.zero G J) (NativeJointOperatorScalarsQuotient.one G J)) = a; rw [NativeJointOperatorScalarsQuotient.zero_add, NativeJointOperatorScalarsQuotient.mul_one]
  one_mul := by intro a; change NativeJointOperatorScalarsQuotient.mul G J (NativeJointOperatorScalarsQuotient.add G J (NativeJointOperatorScalarsQuotient.zero G J) (NativeJointOperatorScalarsQuotient.one G J)) a = a; rw [NativeJointOperatorScalarsQuotient.zero_add, NativeJointOperatorScalarsQuotient.one_mul]
  left_distrib := NativeJointOperatorScalarsQuotient.mul_add G J
  right_distrib := NativeJointOperatorScalarsQuotient.add_mul G J
  zero_mul := NativeJointOperatorScalarsQuotient.zero_mul G J
  mul_zero := NativeJointOperatorScalarsQuotient.mul_zero G J
  pow_zero := by intro a; exact (NativeJointOperatorScalarsQuotient.zero_add G J (NativeJointOperatorScalarsQuotient.one G J)).symm
  pow_succ := by intros; rfl
  ofNat_succ := by intro n; change NativeJointOperatorScalarsQuotient.add G J _ (NativeJointOperatorScalarsQuotient.one G J) = NativeJointOperatorScalarsQuotient.add G J _ (NativeJointOperatorScalarsQuotient.add G J (NativeJointOperatorScalarsQuotient.zero G J) (NativeJointOperatorScalarsQuotient.one G J)); rw [NativeJointOperatorScalarsQuotient.zero_add]; rfl
  ofNat_eq_natCast := by intros; rfl
  nsmul_eq_natCast_mul := by intros; rfl
  neg_add_cancel := NativeJointOperatorScalarsQuotient.neg_add G J
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := by intro n a; change NativeJointOperatorScalarsQuotient.mul G J (intValue G J (-n)) a = NativeJointOperatorScalarsQuotient.neg G J (NativeJointOperatorScalarsQuotient.mul G J (intValue G J n) a); rw [intValue_neg, neg_mul]
  zsmul_natCast_eq_nsmul := by intros; rfl
  intCast_ofNat := by intros; rfl
  intCast_neg := intValue_neg G J
  mul_comm := NativeJointOperatorScalarsQuotient.mul_comm G J

variable (K : Reflection G J)

def star : Scalar G J → Scalar G J := NativeJointOperatorReflectionQuotient.star G J K

theorem star_involutive (a : Scalar G J) : star G J K (star G J K a) = a := NativeJointOperatorReflectionQuotient.star_involutive G J K a

theorem star_zero : star G J K 0 = 0 := NativeJointOperatorReflectionQuotient.star_zero G J K

theorem star_one : star G J K 1 = 1 := by
  change star G J K (NativeJointOperatorScalarsQuotient.add G J (NativeJointOperatorScalarsQuotient.zero G J) (NativeJointOperatorScalarsQuotient.one G J)) = NativeJointOperatorScalarsQuotient.add G J (NativeJointOperatorScalarsQuotient.zero G J) (NativeJointOperatorScalarsQuotient.one G J)
  rw [NativeJointOperatorScalarsQuotient.zero_add]; exact NativeJointOperatorReflectionQuotient.star_one G J K

theorem star_neg (a : Scalar G J) : star G J K (-a) = -star G J K a := NativeJointOperatorReflectionQuotient.star_neg G J K a

theorem star_add (a b : Scalar G J) : star G J K (a+b) = star G J K a + star G J K b := NativeJointOperatorReflectionQuotient.star_add G J K a b

theorem star_mul (a b : Scalar G J) : star G J K (a*b) = star G J K a * star G J K b := NativeJointOperatorReflectionQuotient.star_mul G J K a b

theorem star_nat (n : Nat) : star G J K (natValue G J n) = natValue G J n := by
  induction n with
  | zero => exact star_zero G J K
  | succ n ih =>
    change NativeJointOperatorReflectionQuotient.star G J K (natValue G J n) = natValue G J n at ih
    change NativeJointOperatorReflectionQuotient.star G J K (NativeJointOperatorScalarsQuotient.add G J (natValue G J n) (NativeJointOperatorScalarsQuotient.one G J)) = _
    rw [NativeJointOperatorReflectionQuotient.star_add, ih, NativeJointOperatorReflectionQuotient.star_one]; rfl

theorem star_int (n : Int) : star G J K (intValue G J n) = intValue G J n := by
  cases n with
  | ofNat n => exact star_nat G J K n
  | negSucc n => exact (star_neg G J K _).trans (congrArg (NativeJointOperatorScalarsQuotient.neg G J) (star_nat G J K (n+1)))

end Concise.NativeScalarOperatorRing
