import NativeJointConstructedGeometry

/-! The compact and hyperbolic homogeneous forms over constructed scalars.
Both signs, Hermitian symmetry and nondegeneracy are derived without a field,
matrix library, ambient complex carrier or positivity axiom. Affine restriction
gives the datum's 1+h and 1-h kernel bases. This does not construct the inverse
of the hyperbolic denominator, prove anisotropy, or identify the full datum.
-/
namespace Concise.NativeJointConstructedDualForms
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsQuotient NativeJointOperatorReflectionQuotient
open NativeJointConstructedGeometry
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

def signed (compact : Bool) (a : Scalar G J) : Scalar G J := if compact then a else neg G J a

theorem signed_zero (compact : Bool) : signed G J compact (zero G J) = zero G J := by
  cases compact
  · exact scalar_neg_zero G J
  · rfl

theorem signed_involutive (compact : Bool) (a : Scalar G J) :
    signed G J compact (signed G J compact a) = a := by
  cases compact
  · exact scalar_neg_neg G J a
  · rfl

theorem signed_eq_zero (compact : Bool) (a : Scalar G J)
    (h : signed G J compact a = zero G J) : a = zero G J :=
  (signed_involutive G J compact a).symm.trans
    ((congrArg (signed G J compact) h).trans (signed_zero G J compact))

abbrev Homogeneous := Coord G J × Scalar G J
def origin3 : Homogeneous G J := (origin G J, zero G J)
def affine (x : Coord G J) : Homogeneous G J := (x, one G J)
def first3 : Homogeneous G J := (firstAxis G J, zero G J)
def second3 : Homogeneous G J := (secondAxis G J, zero G J)
def third3 : Homogeneous G J := (origin G J, one G J)

variable (K : Reflection G J)

def form (compact : Bool) (x y : Homogeneous G J) : Scalar G J :=
  add G J (mul G J (star G J K x.2) y.2)
    (signed G J compact (pairing G J K x.1 y.1))

theorem signed_star (compact : Bool) (a : Scalar G J) :
    star G J K (signed G J compact a) = signed G J compact (star G J K a) := by
  cases compact
  · exact star_neg G J K a
  · rfl

theorem form_hermitian (compact : Bool) (x y : Homogeneous G J) :
    form G J K compact y x = star G J K (form G J K compact x y) := by
  unfold form
  rw [star_add, star_mul, star_involutive, signed_star, ← pairing_swap]
  rw [mul_comm G J (star G J K y.2)]

theorem form_affine (compact : Bool) (x y : Coord G J) :
    form G J K compact (affine G J x) (affine G J y) =
      add G J (one G J) (signed G J compact (pairing G J K x y)) := by
  simp only [form, affine, star_one, one_mul]

theorem compact_affine (x y : Coord G J) :
    form G J K true (affine G J x) (affine G J y) =
      add G J (one G J) (pairing G J K x y) := form_affine G J K true x y

theorem hyperbolic_affine (x y : Coord G J) :
    form G J K false (affine G J x) (affine G J y) =
      add G J (one G J) (neg G J (pairing G J K x y)) := form_affine G J K false x y

theorem form_first (compact : Bool) (x : Homogeneous G J) :
    form G J K compact x (first3 G J) = signed G J compact (star G J K x.1.1) := by
  simp only [form, first3, mul_zero, zero_add, pairing_firstAxis]

theorem form_second (compact : Bool) (x : Homogeneous G J) :
    form G J K compact x (second3 G J) = signed G J compact (star G J K x.1.2) := by
  simp only [form, second3, mul_zero, zero_add, pairing_secondAxis]

theorem form_third (compact : Bool) (x : Homogeneous G J) :
    form G J K compact x (third3 G J) = star G J K x.2 := by
  simp only [form, third3, pairing, origin, mul_one, mul_zero, zero_add,
    signed_zero, add_zero]

theorem form_nondegenerate (compact : Bool) (x : Homogeneous G J)
    (h : ∀ y, form G J K compact x y = zero G J) : x = origin3 G J := by
  have h1 := h (first3 G J)
  have h2 := h (second3 G J)
  have h3 := h (third3 G J)
  rw [form_first] at h1
  rw [form_second] at h2
  rw [form_third] at h3
  have a := congrArg (star G J K) (signed_eq_zero G J compact _ h1)
  have b := congrArg (star G J K) (signed_eq_zero G J compact _ h2)
  have c := congrArg (star G J K) h3
  rw [star_involutive, star_zero] at a b c
  exact Prod.ext (Prod.ext a b) c

/-- A self-real diagonal follows from Hermitian symmetry alone, with no order. -/
theorem diagonal_star (compact : Bool) (x : Homogeneous G J) :
    star G J K (form G J K compact x x) = form G J K compact x x :=
  (form_hermitian G J K compact x x).symm

end Concise.NativeJointConstructedDualForms
