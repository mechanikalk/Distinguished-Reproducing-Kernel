import NativeCompactSectionCore

/-! The inverse-multinomial pairing calculated from the actual compact kernel.
No inner-product structure is an input. No square-root normalization is used. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompactSectionPairing
open NativeCompactSectionCore
open NativeGaussianRational (Scalar)
open NativeDatumPointGeometry (Point scalarOps)
open NativeGaussianScalarAlgebra (star star_add star_mul star_involutive)

theorem weights_star : ∀ i, star (weights i) = weights i := by decide

def pairing (c d : Vector) : Scalar :=
  sum10 (fun i => star (c i) * d i / weights i)

theorem pairing_zero_right (c : Vector) : pairing c vectorZero = 0 := by
  simp only [pairing, sum10, vectorZero]
  grind

theorem pairing_add_right (c d e : Vector) :
    pairing c (vectorAdd d e) = pairing c d + pairing c e := by
  simp only [pairing, sum10, vectorAdd]
  grind

theorem pairing_scale_right (c d : Vector) (a : Scalar) :
    pairing c (vectorScale a d) = a * pairing c d := by
  simp only [pairing, sum10, vectorScale]
  grind

theorem pairing_hermitian (c d : Vector) : star (pairing c d) = pairing d c := by
  simp only [pairing, sum10, star_add, NativeGaussianRational.star_div,
    star_mul, star_involutive, weights_star]
  grind

theorem pairing_add_left (c d e : Vector) :
    pairing (vectorAdd c d) e = pairing c e + pairing d e := by
  simp only [pairing, sum10, vectorAdd, star_add]
  grind

theorem pairing_scale_left (c d : Vector) (a : Scalar) :
    pairing (vectorScale a c) d = star a * pairing c d := by
  simp only [pairing, sum10, vectorScale, star_mul]
  grind

theorem coefficient_reproducing (w : Point) (c : Vector) (i : Fin 10) :
    star (kernelCoefficients w i) * c i / weights i = c i * monomial w i := by
  have hw : weights i * (weights i)⁻¹ = 1 :=
    NativeGaussianRational.mul_inv_cancel (weights_nonzero i)
  simp only [kernelCoefficients, star_mul, weights_star, star_involutive]
  grind

/-- Evaluation is reproduced by the exact native kernel coefficient vector. -/
theorem reproducing (w : Point) (c : Vector) :
    pairing (kernelCoefficients w) c = synthesis c w := by
  unfold pairing synthesis
  exact congrArg sum10 (funext (coefficient_reproducing w c))

/-- The resulting pairing has precisely the original compact kernel Gram values. -/
theorem kernel_gram (z w : Point) :
    pairing (kernelCoefficients z) (kernelCoefficients w) =
      NativeJointGenericSentence.kernel (Index := Unit) scalarOps true z w := by
  rw [reproducing, kernel_expansion]

end Concise.NativeCompactSectionPairing
