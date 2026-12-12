import Drk.Papers.NoFreeParameters.QuaternionicGeneratorContraction

noncomputable section
open Drk.FPL QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
open Quaternion
local notation "ℍ" => Quaternion ℝ

-- The same beta=Im(star x*y) gives different answers for the two real actions.
example : contraction (left iUnit) = 0 := unit_i_contractions.1
example : contraction (right iUnit) = ![4, 0, 0] := unit_i_contractions.2

-- Both obey the nonzero scalar quadratic on the whole real horizontal carrier.
example : left iUnit * left iUnit = -LinearMap.id ∧
    right iUnit * right iUnit = -LinearMap.id := ⟨left_i_square, right_i_square⟩

-- Both preserve the maintained quaternionic squared norm.
example (x : ℍ) : normSq (left iUnit x) = normSq x ∧
    normSq (right iUnit x) = normSq x :=
  ⟨left_i_preserves_normSq x, right_i_preserves_normSq x⟩

-- The vanishing left contraction is not caused by a zero generator.
example : left iUnit ≠ 0 ∧ contraction (left iUnit) = 0 := by
  refine ⟨?_, contraction_left iUnit⟩
  intro hzero
  have h := congrArg (fun Q : ℍ →ₗ[ℝ] ℍ => (Q 1).imI) hzero
  norm_num [left, iUnit] at h

-- Right action detects every imaginary coefficient, not just the i direction.
example (z : Vertical) : contraction (right (pure z)) = (4 : ℝ) • z := by
  rw [contraction_right, imaginary_pure]

-- A real coefficient contributes no imaginary primitive response.
example (r : ℝ) : contraction (right (r : ℍ)) = 0 := by
  rw [contraction_right]
  funext k
  fin_cases k <;> simp [imaginary]

-- This is actual geometric transport, and the right-i generator is moved.
example : contraction (right (conjugation unitJ iUnit)) = ![0, 0, -4] := by
  rw [right_contraction_transport unitJ unitJ_normSq, unit_i_contractions.2,
    unitJ_verticalAction]
  funext k
  fin_cases k <;>
    norm_num [VerticalRotationObstruction.rotation_apply, Fin.ext_iff, Matrix.cons_val_two]

-- The zero left contraction survives every orthonormal change of real frame.
example (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.transpose * A = 1) :
    (∑ a : Fin 4, beta (coordinates.symm (A.mulVec (Pi.single a 1)))
      (left iUnit (coordinates.symm (A.mulVec (Pi.single a 1))))) = 0 := by
  rw [orthogonal_basis_independent _ A hA, contraction_left]

-- The nonzero right contraction is likewise independent of that frame.
example (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.transpose * A = 1) :
    (∑ a : Fin 4, beta (coordinates.symm (A.mulVec (Pi.single a 1)))
      (right iUnit (coordinates.symm (A.mulVec (Pi.single a 1))))) = ![4, 0, 0] := by
  rw [orthogonal_basis_independent _ A hA, unit_i_contractions.2]

#print axioms quaternionBasis_apply
#print axioms quaternionBasis_orthonormal
#print axioms beta_apply
#print axioms contraction_left
#print axioms contraction_right
#print axioms iUnit_square
#print axioms iUnit_normSq
#print axioms left_i_square
#print axioms right_i_square
#print axioms left_i_preserves_normSq
#print axioms right_i_preserves_normSq
#print axioms unit_i_contractions
#print axioms spatial_bracket
#print axioms spatial_gram
#print axioms left_intertwines
#print axioms right_intertwines
#print axioms right_contraction_transport
#print axioms left_contraction_transport
#print axioms coordinates_single
#print axioms coordinates_gram
#print axioms coordinateBeta_apply
#print axioms coordinateMatrix_apply
#print axioms coordinate_contraction
#print axioms orthogonal_basis_independent
