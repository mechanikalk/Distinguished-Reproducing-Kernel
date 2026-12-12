import Drk.Papers.NoFreeParameters.IntrinsicCompanionSelection
import Drk.Papers.NoFreeParameters.SymmetricCandidateStates
import Drk.Papers.NoFreeParameters.ActualSuccessorCovariance
import Drk.Papers.NoFreeParameters.SuccessiveReturnEvaluation
import Drk.Papers.NoFreeParameters.KernelCompactDuality
import Drk.Papers.NoFreeParameters.ConstructedDualReturn

/-!
The symmetry test is conditional on the response and on the symmetries
of its input. An arbitrary carried state may contain further information.
The dimension test below uses no kernel profile, rank assumption or return law.
-/

noncomputable section
namespace Drk.FPL.SelectionBySymmetry

open Matrix CarriedAnchorFrame GlobalReturnSuccessor
open SymmetricCandidateStates (coordinateAnchor coordinateAnchor_normSq)

/-- At one coordinate anchor a nonzero transverse vector fixed by its
determinant-one unitary stabilizer exists precisely in dimension two. -/
theorem fixed_companion_iff_two (n : ℕ) :
    (∃ (a : Fin n) (v : Fin n → ℂ), v a = 0 ∧ v ≠ 0 ∧
      ∀ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 → U.det = 1 →
        U *ᵥ coordinateAnchor a = coordinateAnchor a → U *ᵥ v = v) ↔ n = 2 := by
  constructor
  · rintro ⟨a, v, horth, hne, hfixed⟩
    exact SymmetricCandidateStates.dimension_two_of_stabilizer_fixed_response
      a v horth hne hfixed
  · rintro rfl
    let u := coordinateAnchor (0 : Fin 2)
    have hu := coordinateAnchor_normSq (0 : Fin 2)
    refine ⟨0, companion 1 u, ?_, ?_, ?_⟩
    · simpa [u, coordinateAnchor, Pi.single_apply] using companion_orthogonal 1 u
    · intro hz
      have h := companion_normSq (δ := 1) norm_one hu
      change ∑ i, Complex.normSq (companion 1 u i) = 1 at h
      simp [hz] at h
    · intro U hU hdet hfix
      have h := ActualSuccessorCovariance.companion_unitary_covariance U hU 1 u hu
      change U *ᵥ u = u at hfix
      rw [hdet, one_mul, hfix] at h
      exact h.symm

/-- The prescribed phase fixes the residual choice within the transverse line. -/
theorem unique_companion (δ : ℂ) (u : Fin 2 → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1) :
    ∃! v : Fin 2 → ℂ, (∑ i, star (u i) * v i) = 0 ∧
      (!![u 0, v 0; u 1, v 1]).det = δ :=
  ⟨companion δ u, ⟨companion_orthogonal δ u, frame_det δ hu⟩,
    fun _ h => companion_unique δ hu h.1 h.2⟩

/-- Applying the same companion rule twice reverses the entering direction. -/
theorem companion_square (δ : ℂ) (hδ : ‖δ‖ = 1) (u : Fin 2 → ℂ) :
    companion δ (companion δ u) = -u := by
  have hn : Complex.normSq δ = 1 := by rw [Complex.normSq_eq_norm_sq, hδ]; norm_num
  have hd : δ * (starRingEnd ℂ) δ = 1 := by
    simpa [Complex.normSq_eq_conj_mul_self, mul_comm] using
      congrArg (fun x : ℝ => (x : ℂ)) hn
  ext i
  fin_cases i <;> simp [companion, ← mul_assoc, hd]

/-- For the library's orientation, the successor frame is (-v, u). -/
theorem renewed_frame (δ : ℂ) (hδ : ‖δ‖ = 1) (u : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    let u' := sharedReturn δ u *ᵥ u
    u' = -companion δ u ∧ companion δ u' = u := by
  dsimp only
  rw [IntrinsicPhaseSuccessor.own_direction hu]
  have hneg (x : Fin 2 → ℂ) : companion δ (-x) = -companion δ x := by
    ext i
    fin_cases i <;> simp [companion]
  rw [hneg, companion_square δ hδ, neg_neg]
  exact ⟨rfl, rfl⟩

end Drk.FPL.SelectionBySymmetry

open Drk.FPL
set_option format.width 160
#print axioms IntrinsicCompanionSelection.exists_det_one_unitary_fixing_coordinate_moving_vector
#print axioms IntrinsicCompanionSelection.dimension_le_two_of_equivariant_transverse_response
#print axioms IntrinsicCompanionSelection.dimension_eq_two_of_equivariant_transverse_response
#print axioms SymmetricCandidateStates.testPacket_stabilizer_fixed
#print axioms SymmetricCandidateStates.dimension_two_of_stabilizer_fixed_response
#print axioms SelectionBySymmetry.fixed_companion_iff_two
#print axioms SelectionBySymmetry.unique_companion
#print axioms CarriedAnchorFrame.companion_normSq
#print axioms ActualSuccessorCovariance.companion_unitary_covariance
#print axioms SelectionBySymmetry.companion_square
#print axioms SelectionBySymmetry.renewed_frame
#print axioms GlobalReturnSuccessor.sharedReturn_unitary
#print axioms GlobalReturnSuccessor.generator_regenerated
#print axioms SuccessiveReturnEvaluation.actual_four_successors
#print axioms KernelCompactDuality.dual_kernel
#print axioms KernelCompactDuality.canonical_reciprocal_cancellation
#print axioms KernelCompactDuality.dual_invariant_iff
#print axioms ConstructedDualReturn.recursive_dual_return
