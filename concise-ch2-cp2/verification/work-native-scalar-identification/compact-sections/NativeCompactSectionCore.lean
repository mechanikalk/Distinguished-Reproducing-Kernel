import NativeGaussianScalarAlgebra
import NativeDatumPointGeometry

/-! Finite coefficient synthesis for the actual native compact cubic kernel.
The ten monomials and positive coefficients are the original section formulas.
Only the constructed Gaussian rational field is used, with no supplied module,
inner product, positivity or finite-dimensionality premise. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompactSectionCore
open NativeGaussianRational (Scalar)
open NativeDatumPointGeometry (Point scalarOps)

abbrev Vector := Fin 10 → Scalar

def vec10 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : Fin 10 → α :=
  fun i => match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | _ => a9

def sum10 (v : Vector) : Scalar :=
  v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9

def vectorZero : Vector := fun _ => 0
def vectorAdd (c d : Vector) : Vector := fun i => c i + d i
def vectorScale (a : Scalar) (c : Vector) : Vector := fun i => a * c i

theorem sum10_add (c d : Vector) : sum10 (vectorAdd c d) = sum10 c + sum10 d := by
  simp only [sum10, vectorAdd]
  grind

theorem sum10_scale (a : Scalar) (c : Vector) : sum10 (vectorScale a c) = a * sum10 c := by
  simp only [sum10, vectorScale]
  grind

def monomial (z : Point) : Vector :=
  vec10 1 z.1 (z.1*z.1) ((z.1*z.1)*z.1) z.2 (z.1*z.2)
    ((z.1*z.1)*z.2) (z.2*z.2) (z.1*(z.2*z.2)) ((z.2*z.2)*z.2)

def weights : Vector := vec10 1 3 3 1 3 6 3 3 3 1

theorem weights_nonzero : ∀ i, weights i ≠ 0 := by decide

def synthesis (c : Vector) (z : Point) : Scalar := sum10 (fun i => c i * monomial z i)

theorem synthesis_zero (z : Point) : synthesis vectorZero z = 0 := by
  simp only [synthesis, sum10, vectorZero]
  grind

theorem synthesis_add (c d : Vector) (z : Point) :
    synthesis (vectorAdd c d) z = synthesis c z + synthesis d z := by
  simp only [synthesis, sum10, vectorAdd]
  grind

theorem synthesis_scale (a : Scalar) (c : Vector) (z : Point) :
    synthesis (vectorScale a c) z = a * synthesis c z := by
  simp only [synthesis, sum10, vectorScale]
  grind

def kernelCoefficients (w : Point) : Vector :=
  fun i => weights i * NativeGaussianRational.star (monomial w i)

/-- Exact expansion of the unchanged compact native kernel. -/
theorem kernel_expansion (z w : Point) :
    NativeJointGenericSentence.kernel (Index := Unit) scalarOps true z w =
      synthesis (kernelCoefficients w) z := by
  change ((1 + (z.1 * NativeGaussianRational.star w.1 + z.2 * NativeGaussianRational.star w.2)) *
      (1 + (z.1 * NativeGaussianRational.star w.1 + z.2 * NativeGaussianRational.star w.2))) *
      (1 + (z.1 * NativeGaussianRational.star w.1 + z.2 * NativeGaussianRational.star w.2)) = _
  simp only [synthesis, sum10, kernelCoefficients, monomial, weights, vec10,
    NativeGaussianScalarAlgebra.star_mul, NativeGaussianScalarAlgebra.star_one]
  grind

abbrev Row := Scalar × Point

def rowCoefficients : List Row → Vector
  | [] => vectorZero
  | row :: rows => vectorAdd (vectorScale row.1 (kernelCoefficients row.2)) (rowCoefficients rows)

/-- Every actual finite native section presentation has these ten coefficients. -/
theorem rows_expansion (rows : List Row) (z : Point) :
    NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps true rows z =
      synthesis (rowCoefficients rows) z := by
  induction rows with
  | nil => exact (synthesis_zero z).symm
  | cons row rows ih =>
    change row.1 * (show Scalar from NativeJointGenericSentence.kernel (Index := Unit) scalarOps true z row.2) +
      (show Scalar from NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps true rows z) = _
    rw [kernel_expansion, ih, rowCoefficients, synthesis_add, synthesis_scale]

end Concise.NativeCompactSectionCore
