import Drk.Papers.NoFreeParameters.VerticalRotationObstruction
import Mathlib.Data.Fin.VecNotation

open Drk.FPL VerticalRotationObstruction BoundaryInvariantLine

private def e0 : Fin 3 → ℝ := ![1, 0, 0]
private def e1 : Fin 3 → ℝ := ![0, 1, 0]
private def quarter : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  rotation 0 1 (by decide)
private def half : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := quarter.trans quarter

-- Inverse and sign conventions are checked independently on a concrete plane.
example : quarter e0 = e1 := by
  funext k
  fin_cases k <;> norm_num [quarter, rotation_apply, e0, e1]

example : quarter.symm e1 = e0 := by
  apply quarter.injective
  simpa using (show quarter e0 = e1 by
    funext k
    fin_cases k <;> norm_num [quarter, rotation_apply, e0, e1]).symm

example : half e0 = -e0 := by
  funext k
  fin_cases k <;> norm_num [half, quarter, rotation_apply, e0]

-- Moving a vector is insufficient: the half-turn still preserves its real line.
example : Invariant (fun _ : Unit => half) (Submodule.span ℝ {e0}) := by
  apply (invariant_span_singleton_iff e0).mpr
  intro _
  apply Submodule.mem_span_singleton.mpr
  refine ⟨-1, ?_⟩
  funext k
  fin_cases k <;> norm_num [half, quarter, rotation_apply, e0]

-- The quarter-turn moves the entire unoriented line, including both signs.
example : quarter e0 ∉ Submodule.span ℝ {e0} :=
  rotation_not_mem_span 0 1 (by decide) e0 (by norm_num [e0])

example : ¬ HasInvariantLine (coordinateRotations 2) := no_invariant_line (by decide)
example : ¬ HasInvariantLine (coordinateRotations 3) := three_dimensional_no_invariant_line
example : ¬ HasInvariantLine (coordinateRotations 7) := seven_dimensional_no_invariant_line

example : ¬ HasInvariantLine (coordinateRotations 0) :=
  not_hasInvariantLine_of_subsingleton

-- The one-dimensional representation really survives; its plane index type is empty.
example : HasInvariantLine (coordinateRotations 1) := by
  rw [hasInvariantLine_iff]
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    have hh := congrFun h (0 : Fin 1)
    norm_num at hh
  · intro g
    exact (g.property (Subsingleton.elim _ _)).elim

#print axioms rotation
#print axioms rotation_apply
#print axioms rotation_apply_left
#print axioms rotation_apply_right
#print axioms rotation_symm
#print axioms rotation_preserves_gram
#print axioms rotation_not_mem_span
#print axioms exists_rotation_not_mem_span
#print axioms coordinateRotations
#print axioms no_invariant_line
#print axioms dimension_eq_one_of_rotation_invariant_line
#print axioms no_invariant_line_of_contains_rotations
#print axioms three_dimensional_no_invariant_line
#print axioms seven_dimensional_no_invariant_line
