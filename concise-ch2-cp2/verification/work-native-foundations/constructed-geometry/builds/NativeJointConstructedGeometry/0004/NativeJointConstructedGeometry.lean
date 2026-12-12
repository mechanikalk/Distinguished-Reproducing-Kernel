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

/-- The pairing is constructed from operator composition and reflected action. -/
def pairing (x y : Coord G J) : Scalar G J :=
  add G J (mul G J (star G J K x.1) y.1) (mul G J (star G J K x.2) y.2)

def norm (x : Coord G J) : Scalar G J := pairing G J K x x

theorem pairing_add_left (x y z : Coord G J) :
    pairing G J K (plus G J x y) z = add G J (pairing G J K x z) (pairing G J K y z) := by
  simp only [pairing, plus, star_add, add_mul]
  exact (scalarGroup G J).add_four _ _ _ _

theorem pairing_add_right (x y z : Coord G J) :
    pairing G J K x (plus G J y z) = add G J (pairing G J K x y) (pairing G J K x z) := by
  simp only [pairing, plus, mul_add]
  exact (scalarGroup G J).add_four _ _ _ _

theorem pairing_neg_left (x y : Coord G J) :
    pairing G J K (negative G J x) y = neg G J (pairing G J K x y) := by
  simp only [pairing, negative, star_neg, scalar_neg_mul, scalar_neg_add]

theorem pairing_neg_right (x y : Coord G J) :
    pairing G J K x (negative G J y) = neg G J (pairing G J K x y) := by
  simp only [pairing, negative, scalar_mul_neg, scalar_neg_add]

theorem pairing_scale_left (a : Scalar G J) (x y : Coord G J) :
    pairing G J K (scale G J a x) y = mul G J (star G J K a) (pairing G J K x y) := by
  simp only [pairing, scale, star_mul, mul_add, mul_assoc]

theorem pairing_scale_right (a : Scalar G J) (x y : Coord G J) :
    pairing G J K x (scale G J a y) = mul G J a (pairing G J K x y) := by
  simp only [pairing, scale, mul_add, mul_comm, scalar_mul_left_comm]

theorem pairing_swap (x y : Coord G J) :
    pairing G J K y x = star G J K (pairing G J K x y) := by
  simp only [pairing, star_add, star_mul, star_involutive, mul_comm]

theorem norm_star (x : Coord G J) : star G J K (norm G J K x) = norm G J K x :=
  (pairing_swap G J K x x).symm

theorem pairing_origin_left (x : Coord G J) : pairing G J K (origin G J) x = zero G J := by
  simp only [pairing, origin, star_zero, zero_mul, zero_add]

theorem companion_orthogonal (x : Coord G J) :
    pairing G J K x (companion G J K x) = zero G J := by
  simp only [pairing, companion, scalar_mul_neg]
  rw [mul_comm G J (star G J K x.2), neg_add]

theorem companion_norm (x : Coord G J) : norm G J K (companion G J K x) = norm G J K x := by
  simp only [norm, pairing, companion, star_neg, star_involutive,
    scalar_neg_mul, scalar_mul_neg, scalar_neg_neg]
  simp only [mul_comm, add_comm]

/-- For a unit pole, the incidence coefficient is the pairing itself. -/
def projected (x p : Coord G J) : Coord G J :=
  plus G J x (negative G J (scale G J (pairing G J K p x) p))

theorem projection_orthogonal (x p : Coord G J) (hp : norm G J K p = one G J) :
    pairing G J K p (projected G J K x p) = zero G J := by
  change pairing G J K p p = one G J at hp
  rw [projected, pairing_add_right, pairing_neg_right, pairing_scale_right, hp, mul_one, add_neg]

theorem scale_zero (x : Coord G J) : scale G J (zero G J) x = origin G J :=
  Prod.ext (zero_mul G J _) (zero_mul G J _)

theorem projection_of_orthogonal (x p : Coord G J)
    (h : pairing G J K p x = zero G J) : projected G J K x p = x := by
  unfold projected
  rw [h, scale_zero]
  exact (congrArg (plus G J x) (coordinateGroup G J).neg_zero).trans
    ((coordinateGroup G J).add_zero x)

theorem projection_idempotent (x p : Coord G J) (hp : norm G J K p = one G J) :
    projected G J K (projected G J K x p) p = projected G J K x p :=
  projection_of_orthogonal G J K _ p (projection_orthogonal G J K x p hp)

theorem projection_unique_coefficient (x p : Coord G J) (hp : norm G J K p = one G J)
    (a : Scalar G J)
    (ha : pairing G J K p (plus G J x (negative G J (scale G J a p))) = zero G J) :
    a = pairing G J K p x := by
  change pairing G J K p p = one G J at hp
  rw [pairing_add_right, pairing_neg_right, pairing_scale_right, hp, mul_one] at ha
  apply (scalarGroup G J).add_right_cancel (a := neg G J a)
  exact (add_neg G J a).trans ha.symm

theorem projection_norm (x p : Coord G J) (hp : norm G J K p = one G J) :
    norm G J K (projected G J K x p) =
      add G J (norm G J K x)
        (neg G J (mul G J (pairing G J K p x) (star G J K (pairing G J K p x)))) := by
  change pairing G J K (plus G J x (negative G J (scale G J (pairing G J K p x) p)))
    (projected G J K x p) = _
  rw [pairing_add_left, pairing_neg_left, pairing_scale_left,
    projection_orthogonal G J K x p hp, mul_zero, scalar_neg_zero, add_zero]
  rw [projected, pairing_add_right, pairing_neg_right, pairing_scale_right,
    pairing_swap G J K p x]
  rfl

/-- Normalized quadrance is derived as the norm of the orthogonal projection. -/
def quadrance (x p : Coord G J) : Scalar G J := norm G J K (projected G J K x p)

/-- The same construction measures spread between normalized directions. -/
def spread (x p : Coord G J) : Scalar G J := quadrance G J K x p

theorem normalized_quadrance (x p : Coord G J)
    (hx : norm G J K x = one G J) (hp : norm G J K p = one G J) :
    quadrance G J K x p = add G J (one G J)
      (neg G J (mul G J (pairing G J K p x) (star G J K (pairing G J K p x)))) := by
  unfold quadrance
  rw [projection_norm G J K x p hp, hx]

theorem normalized_spread (x p : Coord G J)
    (hx : norm G J K x = one G J) (hp : norm G J K p = one G J) :
    spread G J K x p = add G J (one G J)
      (neg G J (mul G J (pairing G J K p x) (star G J K (pairing G J K p x)))) :=
  normalized_quadrance G J K x p hx hp

def firstAxis : Coord G J := (one G J, zero G J)
def secondAxis : Coord G J := (zero G J, one G J)

theorem firstAxis_unit : norm G J K (firstAxis G J) = one G J := by
  simp only [norm, pairing, firstAxis, star_one, star_zero, one_mul, zero_mul, add_zero]

theorem secondAxis_unit : norm G J K (secondAxis G J) = one G J := by
  simp only [norm, pairing, secondAxis, star_one, star_zero, one_mul, zero_mul, zero_add]

theorem pairing_firstAxis (x : Coord G J) :
    pairing G J K x (firstAxis G J) = star G J K x.1 := by
  simp only [pairing, firstAxis, mul_one, mul_zero, add_zero]

theorem pairing_secondAxis (x : Coord G J) :
    pairing G J K x (secondAxis G J) = star G J K x.2 := by
  simp only [pairing, secondAxis, mul_one, mul_zero, zero_add]

/-- Nondegeneracy is proved from the two coordinate tests, not assumed. -/
theorem pairing_separates (x y : Coord G J)
    (h : ∀ z, pairing G J K x z = pairing G J K y z) : x = y := by
  have h1 := congrArg (star G J K) (h (firstAxis G J))
  have h2 := congrArg (star G J K) (h (secondAxis G J))
  rw [pairing_firstAxis, pairing_firstAxis, star_involutive, star_involutive] at h1
  rw [pairing_secondAxis, pairing_secondAxis, star_involutive, star_involutive] at h2
  exact Prod.ext h1 h2

theorem pairing_nondegenerate (x : Coord G J)
    (h : ∀ y, pairing G J K x y = zero G J) : x = origin G J :=
  pairing_separates G J K x (origin G J)
    (fun y => (h y).trans (pairing_origin_left G J K y).symm)

theorem axis_expansion (x : Coord G J) :
    plus G J (scale G J x.1 (firstAxis G J))
      (scale G J x.2 (secondAxis G J)) = x := by
  apply Prod.ext
  · exact (congrArgTwo (add G J) (mul_one G J _) (mul_zero G J _)).trans (add_zero G J _)
  · exact (congrArgTwo (add G J) (mul_zero G J _) (mul_one G J _)).trans (zero_add G J _)

def linearFunctional (f : Coord G J → Scalar G J) : Prop :=
  (∀ x y, f (plus G J x y) = add G J (f x) (f y)) ∧
  (∀ a x, f (scale G J a x) = mul G J a (f x))

/-- The coefficients are read from the functional's action on the constructed axes. -/
def representingPole (f : Coord G J → Scalar G J) : Coord G J :=
  (star G J K (f (firstAxis G J)), star G J K (f (secondAxis G J)))

theorem pole_represents (f : Coord G J → Scalar G J) (hf : linearFunctional G J f)
    (x : Coord G J) : pairing G J K (representingPole G J K f) x = f x := by
  calc
    pairing G J K (representingPole G J K f) x =
        add G J (mul G J x.1 (f (firstAxis G J))) (mul G J x.2 (f (secondAxis G J))) := by
      simp only [pairing, representingPole, star_involutive, mul_comm]
    _ = f (plus G J (scale G J x.1 (firstAxis G J))
          (scale G J x.2 (secondAxis G J))) := by rw [hf.1, hf.2, hf.2]
    _ = f x := congrArg f (axis_expansion G J x)

/-- A finite-coordinate Riesz/polarity statement with an explicit unique witness. -/
theorem pole_exists_unique (f : Coord G J → Scalar G J) (hf : linearFunctional G J f) :
    ∃ p : Coord G J, (∀ x, pairing G J K p x = f x) ∧
      ∀ q, (∀ x, pairing G J K q x = f x) → q = p := by
  refine ⟨representingPole G J K f, pole_represents G J K f hf, ?_⟩
  intro q hq
  exact pairing_separates G J K q _
    (fun x => (hq x).trans (pole_represents G J K f hf x).symm)

end Concise.NativeJointConstructedGeometry
