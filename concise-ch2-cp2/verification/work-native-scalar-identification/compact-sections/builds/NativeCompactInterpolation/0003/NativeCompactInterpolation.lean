import NativeCompactSectionCore
import NativeDatumKernelDomain

/-! The original ten interior rational probes and their literal inverse
interpolation table, checked over the constructed field. No rank, module,
independence, interpolation or span assumption is supplied. -/
set_option genInjectivity false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeCompactInterpolation
open NativeGaussianRational (Scalar ofRat)
open NativeDatumPointGeometry (Point)
open NativeCompactSectionCore

abbrev Matrix := Fin 10 → Fin 10 → Scalar

def probeRat : Fin 10 → Rat × Rat := vec10
  (0,0) (1/8,0) (2/8,0) (3/8,0) (0,1/8)
  (1/8,1/8) (2/8,1/8) (0,2/8) (1/8,2/8) (0,3/8)

def probe (i : Fin 10) : Point := (ofRat (probeRat i).1,ofRat (probeRat i).2)

def interpolationRat : Fin 10 → Fin 10 → Rat := vec10
  (vec10 1 0 0 0 0 0 0 0 0 0)
  (vec10 (-44/3) 24 (-12) (8/3) 0 0 0 0 0 0)
  (vec10 64 (-160) 128 (-32) 0 0 0 0 0 0)
  (vec10 (-256/3) 256 (-256) (256/3) 0 0 0 0 0 0)
  (vec10 (-44/3) 0 0 0 24 0 0 (-12) 0 (8/3))
  (vec10 128 (-160) 32 0 (-160) 192 (-32) 32 (-32) 0)
  (vec10 (-256) 512 (-256) 0 256 (-512) 256 0 0 0)
  (vec10 64 0 0 0 (-160) 0 0 128 0 (-32))
  (vec10 (-256) 256 0 0 512 (-512) 0 (-256) 256 0)
  (vec10 (-256/3) 0 0 0 256 0 0 (-256) 0 (256/3))

def interpolationMatrix : Matrix := fun i j => ofRat (interpolationRat i j)
def evaluationMatrix : Matrix := fun i j => monomial (probe i) j

def matrixAction (m : Matrix) (c : Vector) : Vector := fun i => sum10 (fun j => m i j * c j)
def matrixMul (m n : Matrix) : Matrix := fun i j => sum10 (fun k => m i k * n k j)
def identityMatrix : Matrix := fun i j => if i = j then 1 else 0

theorem matrixAction_mul (m n : Matrix) (c : Vector) :
    matrixAction (matrixMul m n) c = matrixAction m (matrixAction n c) := by
  funext i
  simp only [matrixAction,matrixMul,sum10]
  grind

theorem identityMatrix_action (c : Vector) : matrixAction identityMatrix c = c := by
  funext i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [matrixAction,identityMatrix,sum10] <;> grind

private theorem scalar_add (a b : Scalar) : a+b = NativeGaussianRational.add a b := rfl
private theorem scalar_mul (a b : Scalar) : a*b = NativeGaussianRational.mul a b := rfl
private theorem scalar_zero : (0 : Scalar) = NativeGaussianRational.zero := rfl
private theorem scalar_one : (1 : Scalar) = NativeGaussianRational.one := rfl

/-- Closed finite arithmetic certificate, proved by rational field arithmetic. -/
theorem interpolation_certificate (i j : Fin 10) :
    matrixMul interpolationMatrix evaluationMatrix i j = identityMatrix i j := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply NativeGaussianRational.Scalar.ext <;>
    simp [matrixMul,interpolationMatrix,evaluationMatrix,identityMatrix,sum10,
      interpolationRat,monomial,probe,probeRat,vec10,
      NativeGaussianRational.ofRat,NativeGaussianRational.natValue,
      scalar_add,scalar_mul,scalar_zero,scalar_one,
      NativeGaussianRational.add,NativeGaussianRational.mul,
      NativeGaussianRational.zero,NativeGaussianRational.one] <;> grind

theorem reverse_interpolation_certificate (i j : Fin 10) :
    matrixMul evaluationMatrix interpolationMatrix i j = identityMatrix i j := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply NativeGaussianRational.Scalar.ext <;>
    simp [matrixMul,interpolationMatrix,evaluationMatrix,identityMatrix,sum10,
      interpolationRat,monomial,probe,probeRat,vec10,
      NativeGaussianRational.ofRat,NativeGaussianRational.natValue,
      scalar_add,scalar_mul,scalar_zero,scalar_one,
      NativeGaussianRational.add,NativeGaussianRational.mul,
      NativeGaussianRational.zero,NativeGaussianRational.one] <;> grind

theorem interpolation_left_inverse : matrixMul interpolationMatrix evaluationMatrix = identityMatrix := by
  funext i j
  exact interpolation_certificate i j

theorem interpolation_right_inverse : matrixMul evaluationMatrix interpolationMatrix = identityMatrix := by
  funext i j
  exact reverse_interpolation_certificate i j

def samples (f : Point → Scalar) : Vector := fun i => f (probe i)
def interpolate (v : Vector) : Vector := matrixAction interpolationMatrix v

theorem evaluation_action (c : Vector) : matrixAction evaluationMatrix c = samples (synthesis c) := by
  funext i
  simp only [matrixAction,evaluationMatrix,samples,synthesis,sum10]
  grind

/-- Ten actual point evaluations recover every coefficient. -/
theorem coefficient_recovery (c : Vector) : interpolate (samples (synthesis c)) = c := by
  rw [interpolate,← evaluation_action,← matrixAction_mul,interpolation_left_inverse,identityMatrix_action]

theorem synthesis_injective (c d : Vector) (h : synthesis c = synthesis d) : c = d :=
  (coefficient_recovery c).symm.trans
    ((congrArg (fun f => interpolate (samples f)) h).trans (coefficient_recovery d))

theorem synthesis_ext (c d : Vector) (h : ∀ z, synthesis c z = synthesis d z) : c = d :=
  synthesis_injective c d (funext h)

theorem coefficients_recover_rows (rows : List Row) :
    interpolate (samples (NativeJointGenericSentence.rowsSection (Index := Unit) NativeDatumPointGeometry.scalarOps true rows)) = rowCoefficients rows := by
  have h : NativeJointGenericSentence.rowsSection (Index := Unit) NativeDatumPointGeometry.scalarOps true rows = synthesis (rowCoefficients rows) :=
    funext (rows_expansion rows)
  rw [h,coefficient_recovery]

theorem rows_equal_iff_coefficients (rows more : List Row) :
    NativeJointGenericSentence.rowsSection (Index := Unit) NativeDatumPointGeometry.scalarOps true rows =
      NativeJointGenericSentence.rowsSection (Index := Unit) NativeDatumPointGeometry.scalarOps true more ↔
      rowCoefficients rows = rowCoefficients more := by
  constructor
  · intro h
    exact (coefficients_recover_rows rows).symm.trans
      ((congrArg (fun f => interpolate (samples f)) h).trans (coefficients_recover_rows more))
  · intro h
    funext z
    rw [rows_expansion,rows_expansion,h]

theorem probes_inside_ball (i : Fin 10) : NativeDatumKernelDomain.Ball (probe i) := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [NativeDatumKernelDomain.Ball,NativeDatumKernelDomain.realNorm,
      NativeGaussianRational.norm,probe,probeRat,vec10,NativeGaussianRational.ofRat] <;> grind

end Concise.NativeCompactInterpolation
