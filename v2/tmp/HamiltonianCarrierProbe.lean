import Drk.Papers.NoFreeParameters.IntrinsicDeterminantLine
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section
namespace Drk.FPL.HamiltonianCarrierProbe
open IntrinsicDeterminantLine
variable {n : Type*} [Fintype n] [DecidableEq n]


open scoped Matrix.Norms.Operator
private def diagHom : (Matrix n n ℂ × Matrix (Fin 1) (Fin 1) ℂ) →+*
    Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ where
  toFun p := Matrix.fromBlocks p.1 0 0 p.2
  map_one' := Matrix.fromBlocks_one
  map_zero' := Matrix.fromBlocks_zero
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Matrix.fromBlocks_add, add_zero]
  map_mul' p q := by simp [Matrix.fromBlocks_multiply]

private theorem diagHom_continuous : Continuous (diagHom (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i <;> cases j <;> simp [diagHom, Matrix.fromBlocks] <;> fun_prop

set_option backward.isDefEq.respectTransparency false in
example (A : Matrix n n ℂ) :
    NormedSpace.exp (carrier A 0) = carrier (NormedSpace.exp A) 1 := by
  simpa [diagHom, carrier] using
    (NormedSpace.map_exp diagHom diagHom_continuous (A, (0 : Matrix (Fin 1) (Fin 1) ℂ))).symm

example (A : Matrix n n ℂ) (c : ℂ) : c • carrier A 0 = carrier (c • A) 0 := by
  simp [carrier, Matrix.fromBlocks_smul]

example (A : Matrix n n ℂ) (hA : A.IsHermitian) : (carrier A 0).IsHermitian := by
  change (carrier A 0).conjTranspose = carrier A 0
  simp only [carrier, zero_smul, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, hA.eq]
end Drk.FPL.HamiltonianCarrierProbe
