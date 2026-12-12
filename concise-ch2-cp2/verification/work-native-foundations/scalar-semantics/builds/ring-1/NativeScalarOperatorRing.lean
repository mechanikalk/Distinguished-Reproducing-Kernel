import NativeJointOperatorReflectionQuotient
import Init.Grind.Ring.Basic

/-! Ring infrastructure is constructed from proved point-action laws.
No complex interpretation, field axiom, inverse operation, or Mathlib import. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeScalarOperatorRing
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
namespace Q := NativeJointOperatorScalarsQuotient
namespace S := NativeJointOperatorReflectionQuotient
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

abbrev Scalar := Q.Scalar G J

def additiveGroup : PointGroup (Scalar G J) where
  zero := Q.zero G J
  neg := Q.neg G J
  add := Q.add G J
  add_assoc := Q.add_assoc G J
  add_comm := Q.add_comm G J
  zero_add := Q.zero_add G J
  neg_add := Q.neg_add G J

def natValue : Nat → Scalar G J
  | 0 => Q.zero G J
  | n + 1 => Q.add G J (natValue n) (Q.one G J)

def intValue : Int → Scalar G J
  | .ofNat n => natValue G J n
  | .negSucc n => Q.neg G J (natValue G J (n+1))

def power (a : Scalar G J) : Nat → Scalar G J
  | 0 => Q.one G J
  | n + 1 => Q.mul G J (power a n) a

theorem neg_mul (a b : Scalar G J) :
    Q.mul G J (Q.neg G J a) b = Q.neg G J (Q.mul G J a b) :=
  (additiveGroup G J).additive_neg (fun x y => Q.add_mul G J x y b) a

theorem intValue_neg (n : Int) :
    intValue G J (-n) = Q.neg G J (intValue G J n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact (additiveGroup G J).neg_zero.symm
    | succ n => rfl
  | negSucc n => exact ((additiveGroup G J).neg_neg _).symm

instance commRing : Lean.Grind.CommRing (Scalar G J) where
  add := Q.add G J
  mul := Q.mul G J
  neg := Q.neg G J
  sub := fun a b => Q.add G J a (Q.neg G J b)
  natCast := ⟨natValue G J⟩
  ofNat := fun n => ⟨natValue G J n⟩
  nsmul := ⟨fun n a => Q.mul G J (natValue G J n) a⟩
  npow := ⟨power G J⟩
  intCast := ⟨intValue G J⟩
  zsmul := ⟨fun n a => Q.mul G J (intValue G J n) a⟩
  add_zero := Q.add_zero G J
  add_comm := Q.add_comm G J
  add_assoc := Q.add_assoc G J
  mul_assoc := Q.mul_assoc G J
  mul_one := by intro a; change Q.mul G J a (Q.add G J (Q.zero G J) (Q.one G J)) = a; rw [Q.zero_add, Q.mul_one]
  one_mul := by intro a; change Q.mul G J (Q.add G J (Q.zero G J) (Q.one G J)) a = a; rw [Q.zero_add, Q.one_mul]
  left_distrib := Q.mul_add G J
  right_distrib := Q.add_mul G J
  zero_mul := Q.zero_mul G J
  mul_zero := Q.mul_zero G J
  pow_zero := by intro a; exact (Q.zero_add G J (Q.one G J)).symm
  pow_succ := by intros; rfl
  ofNat_succ := by intro n; change Q.add G J _ (Q.one G J) = Q.add G J _ (Q.add G J (Q.zero G J) (Q.one G J)); rw [Q.zero_add]
  ofNat_eq_natCast := by intros; rfl
  nsmul_eq_natCast_mul := by intros; rfl
  neg_add_cancel := Q.neg_add G J
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := by intro n a; change Q.mul G J (intValue G J (-n)) a = Q.neg G J (Q.mul G J (intValue G J n) a); rw [intValue_neg, neg_mul]
  zsmul_natCast_eq_nsmul := by intros; rfl
  intCast_ofNat := by intros; rfl
  intCast_neg := intValue_neg G J
  mul_comm := Q.mul_comm G J

variable (K : Reflection G J)

def star : Scalar G J → Scalar G J := S.star G J K

theorem star_involutive (a : Scalar G J) : star G J K (star G J K a) = a := S.star_involutive G J K a

theorem star_zero : star G J K 0 = 0 := S.star_zero G J K

theorem star_one : star G J K 1 = 1 := by
  change star G J K (Q.add G J (Q.zero G J) (Q.one G J)) = Q.add G J (Q.zero G J) (Q.one G J)
  rw [Q.zero_add]; exact S.star_one G J K

theorem star_neg (a : Scalar G J) : star G J K (-a) = -star G J K a := S.star_neg G J K a

theorem star_add (a b : Scalar G J) : star G J K (a+b) = star G J K a + star G J K b := S.star_add G J K a b

theorem star_mul (a b : Scalar G J) : star G J K (a*b) = star G J K a * star G J K b := S.star_mul G J K a b

theorem star_nat (n : Nat) : star G J K (natValue G J n) = natValue G J n := by
  induction n with
  | zero => exact star_zero G J K
  | succ n ih =>
    change S.star G J K (Q.add G J (natValue G J n) (Q.one G J)) = _
    rw [S.star_add, ih, S.star_one]; rfl

theorem star_int (n : Int) : star G J K (intValue G J n) = intValue G J n := by
  cases n with
  | ofNat n => exact star_nat G J K n
  | negSucc n => exact (star_neg G J K _).trans (congrArg (Q.neg G J) (star_nat G J K (n+1)))

end Concise.NativeScalarOperatorRing
