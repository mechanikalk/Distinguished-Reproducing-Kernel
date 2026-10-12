import Drk.Papers.NoFreeParameters.QuaternionicKernelLiftAudit

open Drk.FPL Matrix KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
  IntrinsicPhaseSuccessor ActualSuccessorCovariance ActualPhaseCharacter
  ProducedPhaseCharacter QuaternionicKernelLiftAudit
open QuaternionicPhaseEmbedding (iCircle)

set_option backward.isDefEq.respectTransparency false

-- The same two genuine complex unitary matrices satisfy the quaternionic
-- finite relation and exactly preserve BOTH signed degree-three kernels.
example (compact : Bool) (z w : Vec) :
    jTransport * iTransport * jTransport⁻¹ = iTransport⁻¹ ∧
      kernel compact 3 ((iTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z)
        ((iTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) = kernel compact 3 z w ∧
      kernel compact 3 ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z)
        ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) = kernel compact 3 z w :=
  ⟨inverting_relation, exact_kernel_returns compact 3 z w⟩

-- Exact kernel lift is compatible with the trivial determinant multiplier.
example :
    (iTransport : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
      (jTransport : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
  ⟨iTransport_det, jTransport_det⟩

-- It is not the actual weight-i phase orbit, even on one admitted state.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index iTransport s) ≠
      decodedPhase (transportState compact Index (axisEmbedding iCircle) s) :=
  decoded_phase_differs_from_actual_quarter hs

-- Adjoining a fixed anchor coordinate does not remove this distinction.
-- These 3-by-3 matrices preserve the literal scalar kernel and determinant,
-- fix e0, and satisfy quaternionic inversion. This is not a full DRK model.
example (compact : Bool) (p : ℕ) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, Complex.I, 0; 0, 0, -Complex.I]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1; 0, -1, 0]
    A.conjTranspose * A = 1 ∧ B.conjTranspose * B = 1 ∧
      A.det = 1 ∧ B.det = 1 ∧
      A.mulVec ![1, 0, 0] = ![1, 0, 0] ∧
      B.mulVec ![1, 0, 0] = ![1, 0, 0] ∧
      B * A * B.conjTranspose = A.conjTranspose ∧
      ∀ z w : Fin 3 → ℂ,
        kernel compact p (A.mulVec z) (A.mulVec w) = kernel compact p z w ∧
          kernel compact p (B.mulVec z) (B.mulVec w) = kernel compact p z w := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, Complex.I, 0; 0, 0, -Complex.I]
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1; 0, -1, 0]
  have hA : A.conjTranspose * A = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hB : B.conjTranspose * B = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  refine ⟨hA, hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Matrix.det_fin_three, Matrix.cons_val_two]
  · norm_num [Matrix.det_fin_three, Matrix.cons_val_two]
  · ext a
    fin_cases a <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  · ext a
    fin_cases a <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  · intro z w
    exact ⟨kernel_unitary_invariant compact p A hA z w,
      kernel_unitary_invariant compact p B hB z w⟩

#print axioms iTransport_square
#print axioms jTransport_square
#print axioms inverting_relation
#print axioms iTransport_det
#print axioms jTransport_det
#print axioms exact_kernel_returns
#print axioms decoded_phase_unchanged
#print axioms iTransport_ne_actual_quarter
#print axioms decoded_phase_differs_from_actual_quarter
