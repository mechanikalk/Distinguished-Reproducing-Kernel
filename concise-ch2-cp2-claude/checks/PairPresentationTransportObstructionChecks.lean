import Drk.Papers.NoFreeParameters.PairPresentationTransportObstruction

open Drk.FPL KernelJetCarrier KernelSectionTransport SymmetricCandidateStates
open CommutatorSelection SectionPresentationTransport PairPresentationTransportObstruction

-- The criterion quantifies over arbitrary expansions; it does not pick a
-- convenient presentation or assume equivariance of their finite values.
example {n : ℕ} (compact : Bool) (U : Matrix (Fin n) (Fin n) ℂ)
    (u v : Vec n) (r : ℂ) (hr : r ≠ 0)
    (e f : Expansion compact (n + 1) (kernelSection compact (n + 1) (r • u))) :
    evaluate compact (n + 1) (tangentGenerator u v)
        (kernelSection compact (n + 1) (r • u)) e =
      pullback U (evaluate compact (n + 1) (tangentGenerator u v)
        (kernelSection compact (n + 1) (r • u)) f) ↔
      U.mulVec ((tangentGenerator u v).mulVec u) = (tangentGenerator u v).mulVec u :=
  fixed_pair_covariance_iff_marker_fixed compact (n + 1) (by omega) U u v r hr e f

private theorem coordinate_pair_noncollinear :
    ¬ ∃ lam : ℂ,
      (tangentGenerator (coordinateAnchor (0 : Fin 3)) (coordinateAnchor 1)).mulVec
          (coordinateAnchor 0) = lam • coordinateAnchor 0 := by
  rintro ⟨lam, heq⟩
  have h := congrFun heq 1
  norm_num [tangentGenerator, pairBlock, coordinateAnchor, Matrix.mulVec,
    dotProduct, Matrix.trace, Fin.sum_univ_succ, Pi.single_apply] at h

-- This concrete three-dimensional pair has a noncollinear calculated
-- response. No admitted branch or exact kernel return is assumed in the test.
example (compact : Bool) (δ : ℂ) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ,
      U.conjTranspose * U = 1 ∧ U.det = 1 ∧
      U.mulVec (coordinateAnchor 0) = coordinateAnchor 0 ∧
      transport U (testPacket compact 3 Unit δ 0 (fun _ => (1 / 2 : ℂ))) =
        testPacket compact 3 Unit δ 0 (fun _ => (1 / 2 : ℂ)) ∧
      U.mulVec (coordinateAnchor 1) ≠ coordinateAnchor 1 ∧
      ∀ e f : Expansion compact 4 (kernelSection compact 4 ((1 / 2 : ℂ) • coordinateAnchor 0)),
        evaluate compact 4 (tangentGenerator (coordinateAnchor 0) (coordinateAnchor 1))
            (kernelSection compact 4 ((1 / 2 : ℂ) • coordinateAnchor 0)) e ≠
          pullback U (evaluate compact 4
            (tangentGenerator (coordinateAnchor 0) (coordinateAnchor 1))
            (kernelSection compact 4 ((1 / 2 : ℂ) • coordinateAnchor 0)) f) :=
  higher_dimension_evaluated_mismatch compact (by norm_num) Unit δ 0
    (fun _ => (1 / 2 : ℂ)) (coordinateAnchor 1) coordinate_pair_noncollinear
    (1 / 2) (by norm_num)

#print axioms evaluated_marker_eq_iff
#print axioms recomputed_marker_eq_iff_fixed
#print axioms fixed_pair_covariance_iff_marker_fixed
#print axioms testPacket_reindexing_covariance_iff
#print axioms second_displacement_moves
#print axioms higher_dimension_evaluated_mismatch
