import Concise.SignedCarrier
import Mathlib.Data.Matrix.Mul

/-!
Shared data for actual signed 3×3 rank-one matrices and their normalized
projectors. These declarations retain the `TraceProjectors` namespace and
existing complex-field model; this lower layer is independent of the finite
factor-certificate semantics that proves their multiplication identity.
-/

noncomputable section
namespace Concise.TraceProjectors
open HermitianCycles
open scoped Matrix

abbrev Operator := Matrix (Fin 3) (Fin 3) ℂ

def dualRow (compact : Bool) (z : Homogeneous) : Homogeneous :=
  ![star (z 0), (if compact then 1 else -1) * star (z 1),
    (if compact then 1 else -1) * star (z 2)]

def rankOne (compact : Bool) (z w : Homogeneous) : Operator :=
  Matrix.vecMulVec z (dualRow compact w)

def projector (compact : Bool) (z : Homogeneous) : Operator :=
  (signedHermitian compact z z)⁻¹ • rankOne compact z z

theorem dualRow_dot (compact : Bool) (x z : Homogeneous) :
    dualRow compact z ⬝ᵥ x = signedHermitian compact x z := by
  cases compact <;> simp [dualRow, dotProduct, Fin.sum_univ_three, signedHermitian] <;> ring

end Concise.TraceProjectors
