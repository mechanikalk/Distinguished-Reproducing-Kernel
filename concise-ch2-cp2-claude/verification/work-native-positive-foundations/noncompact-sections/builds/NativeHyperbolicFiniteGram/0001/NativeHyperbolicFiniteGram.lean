import NativeHyperbolicFiniteFeatures

/-! Positive Gram forms for arbitrary finite rows of the exact inverse-cubic
truncations, and their exact remainder against the native hyperbolic kernel.
The finite feature formula is proved; no PSD hypothesis is supplied. -/
set_option genInjectivity false
namespace Concise.NativeHyperbolicFiniteGram
open NativeGaussianRational (Scalar ofRat)
open NativeGaussianScalarAlgebra (star star_add star_mul star_involutive)
open NativeDatumPointGeometry (Point scalarOps)
open NativeDatumKernelDomain (overlap Ball)
open NativeHyperbolicSeries (partialSum remainder)
open NativeHyperbolicFiniteFeatures

abbrev Row := Scalar × Point

def rowVector (n : Nat) : List Row → Coefficients n
  | [] => zero n
  | r :: rows => add n (scale n r.1 (coherent n r.2)) (rowVector n rows)

def rowResponse (n : Nat) (rows : List Row) (z : Point) : Scalar :=
  rows.foldr (fun r acc => r.1 * partialSum n (overlap z r.2) + acc) 0

def gram (n : Nat) (rows more : List Row) : Scalar :=
  rows.foldr (fun r acc => star r.1 * rowResponse n more r.2 + acc) 0

theorem pairing_zero_right (n : Nat) (a : Coefficients n) : pairing n a (zero n) = 0 := by
  rw [← pairing_hermitian n (zero n) a, pairing_zero_left]
  exact NativeGaussianScalarAlgebra.star_zero

theorem pairing_add_right (n : Nat) (a b c : Coefficients n) :
    pairing n a (add n b c) = pairing n a b + pairing n a c := by
  rw [← pairing_hermitian n (add n b c) a, pairing_add_left, star_add,
    pairing_hermitian, pairing_hermitian]

theorem pairing_scale_right (n : Nat) (s : Scalar) (a b : Coefficients n) :
    pairing n a (scale n s b) = s * pairing n a b := by
  rw [← pairing_hermitian n (scale n s b) a, pairing_scale_left, star_mul,
    star_involutive, pairing_hermitian]

theorem row_reproducing (n : Nat) (rows : List Row) (z : Point) :
    pairing n (coherent n z) (rowVector n rows) = rowResponse n rows z := by
  induction rows with
  | nil => exact pairing_zero_right n _
  | cons r rows ih =>
    change pairing n (coherent n z)
      (add n (scale n r.1 (coherent n r.2)) (rowVector n rows)) =
      r.1 * partialSum n (overlap z r.2) + rowResponse n rows z
    rw [pairing_add_right, pairing_scale_right, kernel_gram, ih]

theorem gram_eq_pairing (n : Nat) (rows more : List Row) :
    gram n rows more = pairing n (rowVector n rows) (rowVector n more) := by
  induction rows with
  | nil => exact (pairing_zero_left n _).symm
  | cons r rows ih =>
    change star r.1 * rowResponse n more r.2 + gram n rows more =
      pairing n (add n (scale n r.1 (coherent n r.2)) (rowVector n rows)) (rowVector n more)
    rw [pairing_add_left, pairing_scale_left, row_reproducing, ih]

theorem gram_energy (n : Nat) (rows : List Row) :
    gram n rows rows = ofRat (energy n (rowVector n rows)) := by
  rw [gram_eq_pairing, pairing_energy]

/-- Exact positive-semidefinite Gram statement, valid for any finite list of
Gaussian-rational points and coefficients, with no ball premise needed. -/
theorem gram_positive (n : Nat) (rows : List Row) :
    ∃ e : Rat, 0 ≤ e ∧ gram n rows rows = ofRat e :=
  ⟨energy n (rowVector n rows), energy_nonnegative n _, gram_energy n rows⟩

theorem gram_zero_iff (n : Nat) (rows : List Row) :
    gram n rows rows = 0 ↔ rowVector n rows = zero n := by
  constructor
  · intro h
    rw [gram_eq_pairing] at h
    exact positive_definite n _ h
  · intro h
    rw [gram_eq_pairing, h, pairing_zero_left]

/-- The finite positive kernel differs from the actual native reciprocal cubic
by the calculated exact remainder. This states no limit or completion. -/
theorem native_kernel_feature_remainder (n : Nat) (z w : Point)
    (hz : Ball z) (hw : Ball w) :
    NativeJointGenericSentence.kernel (Index := Unit) scalarOps false z w -
      pairing n (coherent n z) (coherent n w) = remainder n (overlap z w) := by
  rw [kernel_gram]
  exact NativeHyperbolicSeries.native_ball_kernel_remainder n z w hz hw

end Concise.NativeHyperbolicFiniteGram
