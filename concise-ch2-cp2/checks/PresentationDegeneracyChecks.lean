import Drk.Papers.NoFreeParameters.PresentationDegeneracy

open Drk.FPL Matrix Filter Topology
open PresentationDegeneracy SymmetricCandidateStates KernelJetCarrier KernelSectionTransport
open SectionFrameReconstruction KernelEvaluationNaturality.Finite

#print axioms actual_section_fixed
#print axioms actual_label_eq_anchor
#print axioms actual_frame_det_zero
#print axioms dimension_le_two_of_actual_frame
#print axioms axial_stage_fixed
#print axioms actual_axial_label_eq_anchor

-- Arbitrary weights, all samples, both kernel signs, and every recursive
-- depth: the evaluated section itself supplies the stabilizer symmetry.
-- No prescribed matrix F or single-kernel-section output is assumed.
example {n : ℕ} (hn : 2 < n) (compact : Bool) (a : Fin n)
    (coeff weights : ℕ → Fin 3 → ℂ) (depth : ℕ) (r : ℂ) :
    let f := stage compact (n + 1)
      (fun k i => coeff k i • coordinateAnchor a) weights depth
      (kernelSection compact (n + 1) (r • coordinateAnchor a))
    labelFromSection (n + 1) f =
      (labelFromSection (n + 1) f a) • coordinateAnchor a := by
  dsimp only
  apply StabilizerSectionDegeneracy.label_eq_anchor_of_stabilizer_fixed hn a (n + 1)
  intro U hU _ hanchor
  exact axial_stage_fixed compact (n + 1) a U hU hanchor coeff weights r depth

-- Columns may be selected from different recursive depths, using different
-- axial sample schedules and weights. They still cannot supply full spatial
-- rank in n>2 under this calculated recipe. This is not a DRK admission claim.
example {n : ℕ} (hn : 2 < n) (compact : Bool) (a : Fin n)
    (coeff weights : Fin n → ℕ → Fin 3 → ℂ) (depth : Fin n → ℕ) (r : Fin n → ℂ) :
    (frameFromSections (n + 1) (fun col => stage compact (n + 1)
      (fun k i => coeff col k i • coordinateAnchor a) (weights col) (depth col)
      (kernelSection compact (n + 1) (r col • coordinateAnchor a)))).det = 0 := by
  apply StabilizerSectionDegeneracy.frame_det_zero_of_stabilizer_fixed hn a (n + 1)
  intro U hU _ hanchor col
  exact axial_stage_fixed compact (n + 1) a U hU hanchor
    (coeff col) (weights col) (r col) (depth col)
