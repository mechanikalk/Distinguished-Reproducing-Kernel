import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! The real Fano-coordinate octonion carrier and its ordered product used by
the paper. Definitions are retained verbatim; unrelated isotropy and boundary
line arguments are omitted from this copy. -/

noncomputable section
namespace Drk.FPL.OctonionicBoundaryObstruction

abbrev Vertical := Fin 7 → ℝ
abbrev Horizontal := ℝ × Vertical

/-- Euclidean pairing on the imaginary coordinates. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.gram
def gram (u v : Vertical) : ℝ := ∑ i, u i * v i

/-- The oriented Fano multiplication table, in imaginary coordinates. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.cross
def cross (u v : Vertical) : Vertical := ![
  (u 1 * v 3 - u 3 * v 1) + (u 4 * v 5 - u 5 * v 4) + (u 2 * v 6 - u 6 * v 2),
  (u 3 * v 0 - u 0 * v 3) + (u 2 * v 4 - u 4 * v 2) + (u 5 * v 6 - u 6 * v 5),
  (u 4 * v 1 - u 1 * v 4) + (u 3 * v 5 - u 5 * v 3) + (u 6 * v 0 - u 0 * v 6),
  (u 0 * v 1 - u 1 * v 0) + (u 5 * v 2 - u 2 * v 5) + (u 4 * v 6 - u 6 * v 4),
  (u 1 * v 2 - u 2 * v 1) + (u 6 * v 3 - u 3 * v 6) + (u 5 * v 0 - u 0 * v 5),
  (u 2 * v 3 - u 3 * v 2) + (u 0 * v 4 - u 4 * v 0) + (u 6 * v 1 - u 1 * v 6),
  (u 3 * v 4 - u 4 * v 3) + (u 1 * v 5 - u 5 * v 1) + (u 0 * v 2 - u 2 * v 0)]

/-- The real octonion product, with its parenthesization explicit. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.octMul
def octMul (x y : Horizontal) : Horizontal :=
  (x.1 * y.1 - gram x.2 y.2, x.1 • y.2 + y.1 • x.2 + cross x.2 y.2)

-- Review role: SUPPORT | OctonionicBoundaryObstruction.octConj
def octConj (x : Horizontal) : Horizontal := (x.1, -x.2)

end Drk.FPL.OctonionicBoundaryObstruction
