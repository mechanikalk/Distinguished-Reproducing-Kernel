import NativeJointOperatorReflectionQuotient

/-! Coordinate geometry constructed over the generated operator scalars.
No field, inverse, complex carrier, or Mathlib geometry is used. The input
point group, quarter-turn, and reflection remain explicit. This construction
does not yet identify its coordinate carrier with the original datum points.
The projection results use exactly a unit-direction equation, not anisotropy.
-/
set_option genInjectivity false
namespace Concise.NativeJointConstructedGeometry
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsQuotient NativeJointOperatorReflectionQuotient
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

def scalarGroup : PointGroup (Scalar G J) where
  zero := zero G J
  add := add G J
  neg := neg G J
  add_assoc := add_assoc G J
  add_comm := add_comm G J
  zero_add := zero_add G J
  neg_add := neg_add G J

theorem scalar_neg_neg (a : Scalar G J) : neg G J (neg G J a) = a :=
  (scalarGroup G J).neg_neg a

theorem scalar_neg_zero : neg G J (zero G J) = zero G J :=
  (scalarGroup G J).neg_zero

theorem scalar_neg_add (a b : Scalar G J) :
    neg G J (add G J a b) = add G J (neg G J a) (neg G J b) :=
  (scalarGroup G J).neg_add_eq a b

theorem scalar_mul_neg (a b : Scalar G J) :
    mul G J a (neg G J b) = neg G J (mul G J a b) :=
  (scalarGroup G J).additive_neg (mul_add G J a) b

theorem scalar_neg_mul (a b : Scalar G J) :
    mul G J (neg G J a) b = neg G J (mul G J a b) := by
  rw [mul_comm G J (neg G J a), scalar_mul_neg, mul_comm G J b a]

theorem scalar_add_left_comm (a b c : Scalar G J) :
    add G J a (add G J b c) = add G J b (add G J a c) := by
  rw [← add_assoc, add_comm G J a b, add_assoc]

theorem scalar_mul_left_comm (a b c : Scalar G J) :
    mul G J a (mul G J b c) = mul G J b (mul G J a c) := by
  rw [← mul_assoc, mul_comm G J a b, mul_assoc]

abbrev Coord := Scalar G J × Scalar G J
def origin : Coord G J := (zero G J, zero G J)
def plus (x y : Coord G J) : Coord G J := (add G J x.1 y.1, add G J x.2 y.2)
def negative (x : Coord G J) : Coord G J := (neg G J x.1, neg G J x.2)
def scale (a : Scalar G J) (x : Coord G J) : Coord G J :=
  (mul G J a x.1, mul G J a x.2)

def coordinateGroup : PointGroup (Coord G J) where
  zero := origin G J
  add := plus G J
  neg := negative G J
  add_assoc := fun _ _ _ => Prod.ext (add_assoc G J _ _ _) (add_assoc G J _ _ _)
  add_comm := fun _ _ => Prod.ext (add_comm G J _ _) (add_comm G J _ _)
  zero_add := fun _ => Prod.ext (zero_add G J _) (zero_add G J _)
  neg_add := fun _ => Prod.ext (neg_add G J _) (neg_add G J _)

variable (K : Reflection G J)

def conjugatePoint (x : Coord G J) : Coord G J := (star G J K x.1, star G J K x.2)
def companion (x : Coord G J) : Coord G J := (neg G J (star G J K x.2), star G J K x.1)
def reflectAxis (x : Coord G J) : Coord G J := (x.1, neg G J x.2)

def coordinateTurn : QuarterTurn (coordinateGroup G J) where
  act := companion G J K
  additive := by
    intro x y
    apply Prod.ext
    · exact (congrArg (neg G J) (star_add G J K _ _)).trans (scalar_neg_add G J _ _)
    · exact star_add G J K _ _
  square := by
    intro x
    apply Prod.ext
    · exact congrArg (neg G J) (star_involutive G J K _)
    · exact (star_neg G J K _).trans (congrArg (neg G J) (star_involutive G J K _))

def coordinateReflection : Reflection (coordinateGroup G J) (coordinateTurn G J K) where
  act := reflectAxis G J
  additive := fun _ _ => Prod.ext rfl (scalar_neg_add G J _ _)
  involutive := fun _ => Prod.ext rfl (scalar_neg_neg G J _)
  anti_commute := by
    intro x
    apply Prod.ext
    · change neg G J (star G J K x.2) = neg G J (neg G J (star G J K (neg G J x.2)))
      rw [star_neg, scalar_neg_neg]
    · rfl

end Concise.NativeJointConstructedGeometry
