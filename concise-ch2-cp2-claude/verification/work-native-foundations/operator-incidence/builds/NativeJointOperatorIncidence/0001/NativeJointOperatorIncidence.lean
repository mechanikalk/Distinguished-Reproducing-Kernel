import NativeJointOperatorCubic
import Concise.IncidenceNegSubCore

/-! The existing literal incidence recipes interpreted in the generated
operator ring. All ring operations and laws come from point addition and the
quarter-turn. No field, complex interpretation, inverse or Mathlib is used.
The resulting nonzero join/meet trees are algebraic incidence computations;
uniqueness of projective joins or meets is not asserted over a general ring.
-/
set_option genInjectivity false
namespace Concise.NativeJointOperatorIncidence
open NativeJointOperatorScalarsCore NativeJointOperatorScalarsQuotient
open IncidenceCertificateCore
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

theorem neg_zero : neg G J (zero G J) = zero G J := (scalarGroup G J).neg_zero
theorem neg_neg (a : Scalar G J) : neg G J (neg G J a) = a := (scalarGroup G J).neg_neg a
theorem neg_sum (a b : Scalar G J) :
    neg G J (add G J a b) = add G J (neg G J a) (neg G J b) :=
  (scalarGroup G J).neg_add_eq a b
theorem mul_neg (a b : Scalar G J) :
    mul G J a (neg G J b) = neg G J (mul G J a b) :=
  (scalarGroup G J).additive_neg (mul_add G J a) b
theorem neg_mul (a b : Scalar G J) :
    mul G J (neg G J a) b = neg G J (mul G J a b) :=
  (scalarGroup G J).additive_neg (fun x y => add_mul G J x y b) a

def value (x y : Scalar G J) (p : SignedPolynomial) : Scalar G J :=
  add G J (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y p.1)
    (neg G J (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y p.2))

theorem value_zero (x y : Scalar G J) : value G J x y sZero = zero G J := by
  change add G J (zero G J) (neg G J (zero G J)) = zero G J
  rw [neg_zero, zero_add]

theorem value_one (x y : Scalar G J) : value G J x y sOne = one G J := by
  change add G J (add G J (mul G J (one G J) (one G J)) (zero G J))
    (neg G J (zero G J)) = one G J
  rw [mul_one, add_zero, neg_zero, add_zero]

theorem value_x (x y : Scalar G J) : value G J x y sX = x := by
  change add G J (add G J (mul G J (mul G J (one G J) x) (one G J)) (zero G J))
    (neg G J (zero G J)) = x
  rw [one_mul, mul_one, add_zero, neg_zero, add_zero]

theorem value_y (x y : Scalar G J) : value G J x y sY = y := by
  change add G J (add G J (mul G J (one G J) (mul G J (one G J) y)) (zero G J))
    (neg G J (zero G J)) = y
  rw [one_mul, one_mul, add_zero, neg_zero, add_zero]

theorem value_add (x y : Scalar G J) (p q : SignedPolynomial) :
    value G J x y (sAdd p q) = add G J (value G J x y p) (value G J x y q) := by
  simp only [value, sAdd, PolynomialSemanticsCore.evaluate_append]
  change add G J (add G J _ _) (neg G J (add G J _ _)) = _
  rw [neg_sum]
  exact (scalarGroup G J).add_four _ _ _ _

theorem value_sub (x y : Scalar G J) (p q : SignedPolynomial) :
    value G J x y (sSub p q) = add G J (value G J x y p) (neg G J (value G J x y q)) := by
  simp only [value, sSub, PolynomialSemanticsCore.evaluate_append]
  change add G J (add G J _ _) (neg G J (add G J _ _)) = _
  rw [neg_sum, neg_sum, neg_neg, (scalarGroup G J).add_four]
  rw [add_comm G J (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y q.2)]

theorem value_mul (x y : Scalar G J) (p q : SignedPolynomial) :
    value G J x y (sMul p q) = mul G J (value G J x y p) (value G J x y q) := by
  simp only [value, sMul, PolynomialSemanticsCore.evaluate_append,
    PolynomialSemanticsCore.evaluate_multiply]
  change add G J (add G J (mul G J _ _) (mul G J _ _))
    (neg G J (add G J (mul G J _ _) (mul G J _ _))) = _
  rw [neg_sum, mul_add, add_mul, add_mul, neg_mul, mul_neg, neg_mul, neg_neg]
  rw [(scalarGroup G J).add_four]
  rw [add_comm G J (mul G J
    (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y p.2)
    (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y q.2))]
  rw [add_comm G J
    (neg G J (mul G J
      (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y p.1)
      (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y q.2)))]

abbrev Coord := Triple (Scalar G J)
def origin : Coord G J := (zero G J, zero G J, zero G J)
def number (a : Scalar G J) : Coord G J := (one G J, a, zero G J)
def difference (a b : Scalar G J) : Scalar G J := add G J a (neg G J b)
def cross (p q : Coord G J) : Coord G J :=
  (difference G J (mul G J p.2.1 q.2.2) (mul G J p.2.2 q.2.1),
   difference G J (mul G J p.2.2 q.1) (mul G J p.1 q.2.2),
   difference G J (mul G J p.1 q.2.1) (mul G J p.2.1 q.1))

def vectorValue (x y : Scalar G J) (p : Triple SignedPolynomial) : Coord G J :=
  (value G J x y p.1, value G J x y p.2.1, value G J x y p.2.2)

theorem cross_meaning (x y : Scalar G J) (p q : Triple SignedPolynomial) :
    vectorValue G J x y (IncidenceCertificateCore.cross p q) =
      cross G J (vectorValue G J x y p) (vectorValue G J x y q) := by
  simp only [vectorValue, IncidenceCertificateCore.cross, cross, difference, value_sub, value_mul]

def coordinates (x y : Scalar G J) : Atom → Coord G J
  | .origin => (one G J, zero G J, zero G J)
  | .xInfinity => (zero G J, one G J, zero G J)
  | .yInfinity => (zero G J, zero G J, one G J)
  | .calibration => (one G J, one G J, one G J)
  | .left => number G J x
  | .right => number G J y

def evaluate (ρ : Atom → Coord G J) : {k : Kind} → Construction k → Coord G J
  | _, .atom a => ρ a
  | _, .join p q => cross G J (evaluate ρ p) (evaluate ρ q)
  | _, .meet p q => cross G J (evaluate ρ p) (evaluate ρ q)

theorem frame_meaning (x y : Scalar G J) (a : Atom) :
    vectorValue G J x y (symbolicFrame a) = coordinates G J x y a := by
  cases a <;> simp only [symbolicFrame, vectorValue, coordinates, number,
    value_zero, value_one, value_x, value_y]

/-- This evaluates the original certificate AST directly, without translating
to a different arithmetic recipe or importing its complex coordinate theorem. -/
theorem construction_meaning (x y : Scalar G J) {k : Kind} (e : Construction k) :
    vectorValue G J x y (eval symbolicFrame e) = evaluate G J (coordinates G J x y) e := by
  induction e with
  | atom a => exact frame_meaning G J x y a
  | join p q hp hq =>
    change vectorValue G J x y (IncidenceCertificateCore.cross _ _) = _
    rw [cross_meaning, hp, hq]
    rfl
  | meet p q hp hq =>
    change vectorValue G J x y (IncidenceCertificateCore.cross _ _) = _
    rw [cross_meaning, hp, hq]
    rfl

theorem value_of_balanced (x y : Scalar G J) (p q : SignedPolynomial)
    (h : Balanced (NativeJointOperatorCubic.interpretation G J) x y p q) :
    value G J x y p = value G J x y q := by
  unfold Balanced balancedLeft balancedRight at h
  rw [PolynomialSemanticsCore.evaluate_append, PolynomialSemanticsCore.evaluate_append] at h
  have he := congrArg (fun a => add G J a
    (add G J (neg G J (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y p.2))
      (neg G J (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y q.2)))) h
  change add G J (add G J _ _) _ = add G J (add G J _ _) _ at he
  rw [(scalarGroup G J).add_four, add_neg, add_zero] at he
  rw [add_comm G J
    (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y p.2),
    (scalarGroup G J).add_four, add_neg, add_zero] at he
  exact he

theorem vector_of_balanced (x y : Scalar G J) (p q : Triple SignedPolynomial)
    (h : Balanced (NativeJointOperatorCubic.interpretation G J) x y p.1 q.1 ∧
      Balanced (NativeJointOperatorCubic.interpretation G J) x y p.2.1 q.2.1 ∧
      Balanced (NativeJointOperatorCubic.interpretation G J) x y p.2.2 q.2.2) :
    vectorValue G J x y p = vectorValue G J x y q :=
  Prod.ext (value_of_balanced G J x y _ _ h.1)
    (Prod.ext (value_of_balanced G J x y _ _ h.2.1) (value_of_balanced G J x y _ _ h.2.2))

theorem addition_coordinates (x y : Scalar G J) :
    evaluate G J (coordinates G J x y) addConstruction = number G J (add G J x y) := by
  have h := vector_of_balanced G J x y addOutput addTarget
    (certified_addition (NativeJointOperatorCubic.interpretation G J) x y)
  rw [addOutput, construction_meaning] at h
  exact h.trans (by simp only [vectorValue, addTarget, number, value_one, value_add,
    value_x, value_y, value_zero])

theorem multiplication_coordinates (x y : Scalar G J) :
    evaluate G J (coordinates G J x y) mulConstruction = number G J (mul G J x y) := by
  have h := vector_of_balanced G J x y mulOutput mulTarget
    (certified_multiplication (NativeJointOperatorCubic.interpretation G J) x y)
  rw [mulOutput, construction_meaning] at h
  exact h.trans (by simp only [vectorValue, mulTarget, number, value_one, value_mul,
    value_x, value_y, value_zero])

theorem negation_coordinates (x y : Scalar G J) :
    evaluate G J (coordinates G J x y) negConstruction = number G J (neg G J x) := by
  have h := vector_of_balanced G J x y _ _
    (IncidenceNegSubCore.negation_certified (NativeJointOperatorCubic.interpretation G J) x y)
  rw [IncidenceNegSubCore.negationOutput, construction_meaning] at h
  exact h.trans (by simp only [vectorValue, IncidenceNegSubCore.negationTarget, number,
    value_one, value_sub, value_x, value_zero, zero_add])

theorem subtraction_coordinates (x y : Scalar G J) :
    evaluate G J (coordinates G J x y) subConstruction = number G J (difference G J x y) := by
  have h := vector_of_balanced G J x y _ _
    (IncidenceNegSubCore.subtraction_certified (NativeJointOperatorCubic.interpretation G J) x y)
  rw [IncidenceNegSubCore.subtractionOutput, construction_meaning] at h
  exact h.trans (by simp only [vectorValue, IncidenceNegSubCore.subtractionTarget, number,
    value_one, value_sub, value_x, value_y, value_zero, difference])

end Concise.NativeJointOperatorIncidence
