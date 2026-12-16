import Drk.Papers.NoFreeParameters.CarriedFrameEquivalence

noncomputable section
open Drk.FPL Drk.FPL.CarriedFrameEquivalence
open CarriedAnchorFrame GlobalReturnSuccessor

#print axioms coordinateChange_frame
#print axioms coordinateChange_unitary
#print axioms coordinateChange_anchor
#print axioms coordinateChange_det
#print axioms frame_unitary_covariance
#print axioms coordinateChange_unique
#print axioms existsUnique_coordinateChange
#print axioms sharedReturn_coordinateChange
#print axioms coordinateChange_self
#print axioms coordinateChange_comp

-- Equal carried determinant phases make this coordinate change determinant
-- one. A differing frame phase is transported by det(U), not confused with
-- the determinant of the reproductive return.
example {δ : ℂ} {u v : Vec} (hδ : ‖δ‖ = 1)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (hv : ∑ i, Complex.normSq (v i) = 1) :
    (coordinateChange δ u δ v).det = 1 := by
  have hδ0 : δ ≠ 0 := by
    intro hz
    simp [hz] at hδ
  exact mul_right_cancel₀ hδ0
    ((coordinateChange_det hδ hu hv).trans (one_mul δ).symm)

-- Phase changes with the same anchor are still a definite frame change.
-- The source and target return matrices transform under exactly that U.
example {δ η : ℂ} {u : Vec} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    (coordinateChange δ u η u).mulVec u = u ∧
      (coordinateChange δ u η u).det * δ = η ∧
      sharedReturn η u = coordinateChange δ u η u * sharedReturn δ u *
        (coordinateChange δ u η u).conjTranspose :=
  ⟨coordinateChange_anchor hδ hu, coordinateChange_det hδ hu hu,
    sharedReturn_coordinateChange hδ hu hη hu⟩

-- A change of frames and its reverse cancel without a projective scalar.
example {δ η : ℂ} {u v : Vec} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (hv : ∑ i, Complex.normSq (v i) = 1) :
    coordinateChange η v δ u * coordinateChange δ u η v = 1 := by
  rw [coordinateChange_comp δ η δ u v u hη hv, coordinateChange_self hδ hu]
