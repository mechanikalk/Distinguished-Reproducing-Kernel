import Drk.Papers.NoFreeParameters.QuaternionicBoundaryObstruction

open Drk.FPL QuaternionicBoundaryObstruction BoundaryInvariantLine Quaternion

private def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
private def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩

-- The convention is Im(conj(x)y), including its sign on the quaternionic basis.
example : bracket (fun _ : Fin 1 => (1 : Quaternion ℝ)) (fun _ => qi) = ![1, 0, 0] := by
  funext k
  fin_cases k <;> norm_num [bracket, imaginary, qi]

example : bracket (fun _ : Fin 1 => qi) (fun _ => qj) = ![0, 0, -1] := by
  funext k
  fin_cases k <;> norm_num [bracket, imaginary, qi, qj]

example : bracket (fun _ : Fin 1 => qj) (fun _ => qi) = ![0, 0, 1] := by
  funext k
  fin_cases k <;> norm_num [bracket, imaginary, qi, qj]

-- Every central direction is an actual bracket as soon as one horizontal coordinate exists.
example (z : Vertical) : ∃ x y : Horizontal 1, bracket x y = z :=
  bracket_surjective 0 z

example : secondLayer 1 = ⊤ := secondLayer_eq_top 0
example : secondLayer 0 = ⊥ := secondLayer_zero_horizontal

-- The geometric quarter-turns move an unoriented line, rather than merely its vector.
example : verticalAction unitI unitI_normSq ![0, 1, 0] = ![0, 0, 1] := by
  rw [unitI_verticalAction]
  funext k
  fin_cases k <;>
    norm_num [VerticalRotationObstruction.rotation_apply, Fin.ext_iff, Matrix.cons_val_two]

example : verticalAction unitJ unitJ_normSq ![0, 0, 1] = ![1, 0, 0] := by
  rw [unitJ_verticalAction]
  funext k
  fin_cases k <;>
    norm_num [VerticalRotationObstruction.rotation_apply, Fin.ext_iff, Matrix.cons_val_two]

example : ¬ HasInvariantLine unitQuaternionRotations := no_invariant_vertical_line

-- The simultaneous-conjugation symmetries fix arbitrary real horizontal labels.
example (x : Fin 4 → ℝ) :
    horizontalConjugation 4 unitI unitI_normSq (fun i => (x i : Quaternion ℝ)) =
      fun i => (x i : Quaternion ℝ) :=
  horizontalConjugation_fixes_real unitI unitI_normSq x

example (x y : Horizontal 2) :
    bracket (horizontalConjugation 2 unitJ unitJ_normSq x)
        (horizontalConjugation 2 unitJ unitJ_normSq y) =
      verticalAction unitJ unitJ_normSq (bracket x y) :=
  horizontalConjugation_bracket unitJ unitJ_normSq x y

#print axioms conjugation_star_inverse
#print axioms conjugation_preserves_normSq
#print axioms verticalAction
#print axioms verticalAction_preserves_normSq
#print axioms bracket_add_left
#print axioms bracket_smul_left
#print axioms bracket_add_right
#print axioms bracket_smul_right
#print axioms bracket_self
#print axioms bracket_equivariant
#print axioms horizontalAction_preserves_gram
#print axioms boundaryAction_preserves_bracket
#print axioms horizontalConjugation_bracket
#print axioms horizontalConjugation_preserves_gram
#print axioms horizontalConjugation_fixes_real
#print axioms bracket_surjective
#print axioms secondLayer_eq_top
#print axioms bracket_zero_horizontal
#print axioms secondLayer_zero_horizontal
#print axioms unitI_verticalAction
#print axioms unitJ_verticalAction
#print axioms no_invariant_vertical_line
