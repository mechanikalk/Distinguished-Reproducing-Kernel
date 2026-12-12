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

theorem add_four (a b c d : Scalar G J) :
    add G J (add G J a b) (add G J c d) = add G J (add G J a c) (add G J b d) :=
  (scalarGroup G J).add_four a b c d

theorem add_swap_four (a b c d : Scalar G J) :
    add G J (add G J a b) (add G J c d) = add G J (add G J a d) (add G J c b) := by
  rw [add_comm G J c d, add_four, add_comm G J b c]

theorem balanced_cancel (a b c d : Scalar G J) (h : add G J a d = add G J b c) :
    add G J a (neg G J b) = add G J c (neg G J d) := by
  have hl : add G J (add G J a d) (add G J (neg G J b) (neg G J d)) =
      add G J a (neg G J b) := by
    rw [add_four G J a d, add_neg, add_zero]
  have hr : add G J (add G J b c) (add G J (neg G J b) (neg G J d)) =
      add G J c (neg G J d) := by
    rw [add_four G J b c, add_neg, zero_add]
  exact hl.symm.trans ((congrArg (fun z => add G J z
    (add G J (neg G J b) (neg G J d))) h).trans hr)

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
  rw [neg_sum, neg_sum, neg_neg, add_four]
  rw [add_comm G J (PolynomialSemanticsCore.evaluate (NativeJointOperatorCubic.interpretation G J) x y q.2)]

theorem value_mul (x y : Scalar G J) (p q : SignedPolynomial) :
    value G J x y (sMul p q) = mul G J (value G J x y p) (value G J x y q) := by
  simp only [value, sMul, PolynomialSemanticsCore.evaluate_append,
    PolynomialSemanticsCore.evaluate_multiply]
  change add G J (add G J (mul G J _ _) (mul G J _ _))
    (neg G J (add G J (mul G J _ _) (mul G J _ _))) = _
  simp only [neg_sum, mul_add, add_mul, neg_mul, mul_neg, neg_neg]
  exact add_swap_four G J _ _ _ _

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
  exact balanced_cancel G J _ _ _ _ h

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

/-- Every leaf and every cross product must be a nonzero coordinate vector.
This predicate alone does not assert projective uniqueness over a ring. -/
def Valid (ρ : Atom → Coord G J) : {k : Kind} → Construction k → Prop
  | _, .atom a => ρ a ≠ origin G J
  | _, .join p q => Valid ρ p ∧ Valid ρ q ∧ evaluate G J ρ (.join p q) ≠ origin G J
  | _, .meet p q => Valid ρ p ∧ Valid ρ q ∧ evaluate G J ρ (.meet p q) ≠ origin G J

theorem cross_origin_left (q : Coord G J) : cross G J (origin G J) q = origin G J := by
  simp only [cross, origin, difference, zero_mul, neg_zero, zero_add]

theorem cross_origin_right (p : Coord G J) : cross G J p (origin G J) = origin G J := by
  simp only [cross, origin, difference, mul_zero, neg_zero, zero_add]

theorem cross_nonzero_inputs {p q : Coord G J} (h : cross G J p q ≠ origin G J) :
    p ≠ origin G J ∧ q ≠ origin G J := by
  constructor
  · intro hp
    exact h ((congrArg (fun v => cross G J v q) hp).trans (cross_origin_left G J q))
  · intro hq
    exact h ((congrArg (cross G J p) hq).trans (cross_origin_right G J p))

/-- Zero absorption makes nonzero final output sufficient for every node.
Neither cancellation of nonzero scalars nor inverses are needed. -/
theorem valid_of_nonzero {ρ : Atom → Coord G J} {k : Kind} (e : Construction k)
    (h : evaluate G J ρ e ≠ origin G J) : Valid G J ρ e := by
  induction e with
  | atom a => exact h
  | join p q hp hq =>
    have hc := cross_nonzero_inputs G J h
    exact ⟨hp hc.1, hq hc.2, h⟩
  | meet p q hp hq =>
    have hc := cross_nonzero_inputs G J h
    exact ⟨hp hc.1, hq hc.2, h⟩

theorem valid_nonzero {ρ : Atom → Coord G J} {k : Kind} {e : Construction k}
    (h : Valid G J ρ e) : evaluate G J ρ e ≠ origin G J := by
  cases e with
  | atom a => exact h
  | join p q => exact h.2.2
  | meet p q => exact h.2.2

theorem number_nonzero (w : Point) (hw : w ≠ G.zero) (a : Scalar G J) :
    number G J a ≠ origin G J :=
  fun h => zero_ne_one G J w hw (congrArg Prod.fst h).symm

theorem addition_valid (w : Point) (hw : w ≠ G.zero) (x y : Scalar G J) :
    Valid G J (coordinates G J x y) addConstruction := by
  apply valid_of_nonzero
  rw [addition_coordinates]
  exact number_nonzero G J w hw _

theorem multiplication_valid (w : Point) (hw : w ≠ G.zero) (x y : Scalar G J) :
    Valid G J (coordinates G J x y) mulConstruction := by
  apply valid_of_nonzero
  rw [multiplication_coordinates]
  exact number_nonzero G J w hw _

theorem negation_valid (w : Point) (hw : w ≠ G.zero) (x y : Scalar G J) :
    Valid G J (coordinates G J x y) negConstruction := by
  apply valid_of_nonzero
  rw [negation_coordinates]
  exact number_nonzero G J w hw _

theorem subtraction_valid (w : Point) (hw : w ≠ G.zero) (x y : Scalar G J) :
    Valid G J (coordinates G J x y) subConstruction := by
  apply valid_of_nonzero
  rw [subtraction_coordinates]
  exact number_nonzero G J w hw _

theorem difference_chain (a b c : Scalar G J) :
    add G J (difference G J a b) (difference G J b c) = difference G J a c := by
  unfold difference
  rw [add_assoc, ← add_assoc G J (neg G J b), neg_add, zero_add]

theorem cycle_cancel (a b c : Scalar G J) :
    add G J (difference G J a b)
      (add G J (difference G J c a) (difference G J b c)) = zero G J := by
  rw [add_comm G J (difference G J c a) (difference G J b c),
    difference_chain, difference_chain, difference, add_neg]

theorem mul_left_comm (a b c : Scalar G J) :
    mul G J a (mul G J b c) = mul G J b (mul G J a c) := by
  rw [← mul_assoc, mul_comm G J a b, mul_assoc]

def dot (p q : Coord G J) : Scalar G J :=
  add G J (mul G J p.1 q.1)
    (add G J (mul G J p.2.1 q.2.1) (mul G J p.2.2 q.2.2))

def Incident (p l : Coord G J) : Prop := dot G J p l = zero G J

theorem dot_comm (p q : Coord G J) : dot G J p q = dot G J q p := by
  unfold dot
  rw [mul_comm G J p.1 q.1, mul_comm G J p.2.1 q.2.1, mul_comm G J p.2.2 q.2.2]

/-- The alternating-minor construction satisfies the literal incidence
equation over the derived ring, even without a field or scalar cancellation. -/
theorem cross_incident_left (p q : Coord G J) : Incident G J p (cross G J p q) := by
  simp only [Incident, dot, cross, difference, mul_add, mul_neg]
  rw [mul_left_comm G J p.2.1 p.1 q.2.2,
    mul_left_comm G J p.2.2 p.1 q.2.1, mul_left_comm G J p.2.2 p.2.1 q.1]
  exact cycle_cancel G J _ _ _

theorem cross_incident_right (p q : Coord G J) : Incident G J q (cross G J p q) := by
  simp only [Incident, dot, cross, difference, mul_add, mul_neg]
  rw [mul_left_comm G J q.1 p.2.1 q.2.2,
    mul_left_comm G J q.1 p.2.2 q.2.1,
    mul_left_comm G J q.2.1 p.2.2 q.1,
    mul_left_comm G J q.2.1 p.1 q.2.2,
    mul_left_comm G J q.2.2 p.1 q.2.1,
    mul_left_comm G J q.2.2 p.2.1 q.1,
    mul_comm G J q.2.1 q.1, mul_comm G J q.2.2 q.2.1, mul_comm G J q.2.2 q.1]
  change add G J
    (difference G J (mul G J p.2.1 (mul G J q.1 q.2.2)) (mul G J p.2.2 (mul G J q.1 q.2.1)))
    (add G J
      (difference G J (mul G J p.2.2 (mul G J q.1 q.2.1)) (mul G J p.1 (mul G J q.2.1 q.2.2)))
      (difference G J (mul G J p.1 (mul G J q.2.1 q.2.2)) (mul G J p.2.1 (mul G J q.1 q.2.2)))) = _
  rw [difference_chain, difference_chain, difference, add_neg]

theorem meet_incident_left (l m : Coord G J) : Incident G J (cross G J l m) l :=
  (dot_comm G J _ _).trans (cross_incident_left G J l m)

theorem meet_incident_right (l m : Coord G J) : Incident G J (cross G J l m) m :=
  (dot_comm G J _ _).trans (cross_incident_right G J l m)

end Concise.NativeJointOperatorIncidence
