import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Paper-support slice; retained declaration bodies are unchanged. -/
noncomputable section
namespace Drk.FPL.IntrinsicDeterminantLine

variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The carrier action on quotient complement plus distinguished line. -/
-- Review role: SUPPORT | IntrinsicDeterminantLine.carrier
def carrier (A : Matrix n n ℂ) (lam : ℂ) : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks A 0 0 (lam • (1 : Matrix (Fin 1) (Fin 1) ℂ))

end Drk.FPL.IntrinsicDeterminantLine
