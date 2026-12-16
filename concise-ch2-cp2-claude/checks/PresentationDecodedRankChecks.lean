import Drk.Papers.NoFreeParameters.PresentationDecodedRank
import Drk.Papers.NoFreeParameters.ActualPresentationOperator

noncomputable section
open Matrix Filter Topology
open Drk.FPL.PresentationDecodedRank Drk.FPL.KernelJetCarrier
open Drk.FPL.SectionPresentationTransport Drk.FPL.SectionFrameReconstruction

#print axioms label_of_evaluated_section
#print axioms label_of_evaluation_limit
#print axioms evaluated_axial_labels
#print axioms evaluated_axial_frame_det_zero
#print axioms label_of_realized_output
#print axioms pair_generated_rank_le_two
#print axioms pair_generated_det_zero
#print axioms consecutive_decoded_det_zero
#print axioms evaluated_consecutive_frame_det_zero

-- Every presentation of every axial section gives the same label, including
-- opposite half-axis labels and the origin. There is no chosen expansion.
example (compact : Bool) {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ)
    (e : (i : Fin 3) → Expansion compact (n + 1)
      (kernelSection compact (n + 1)
        (Drk.FPL.SymmetricCandidateStates.threeCoefficients i • u))) (i : Fin 3) :
    labelFromSection (n + 1)
      (evaluate compact (n + 1) F
        (kernelSection compact (n + 1)
          (Drk.FPL.SymmetricCandidateStates.threeCoefficients i • u)) (e i)) =
      Drk.FPL.SymmetricCandidateStates.threeCoefficients i • F.mulVec u :=
  evaluated_axial_labels compact (n + 1) (by omega) F u _ e i

-- Decoding a presentation limit is performed after identifying its section.
-- Pointwise convergence suffices; no continuity of the derivative decoder.
example (compact : Bool) {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (f : Section n)
    (e : ℕ → Expansion compact (n + 1)
      (kernelSection compact (n + 1) ((1 / 2 : ℂ) • u)))
    (hlim : Tendsto (fun j => evaluate compact (n + 1) F
      (kernelSection compact (n + 1) ((1 / 2 : ℂ) • u)) (e j)) atTop (𝓝 f)) :
    labelFromSection (n + 1) f = (1 / 2 : ℂ) • F.mulVec u := by
  rw [label_of_evaluation_limit atTop compact (n + 1) (by omega) F
    ((1 / 2 : ℂ) • u) e f hlim, Matrix.mulVec_smul]

-- Selecting source AND produced columns does not create a third direction.
-- This is a finite readout calculation, not an asserted CH3 DRK countermodel.
example (compact : Bool) (F : Matrix (Fin 3) (Fin 3) ℂ) (u c : Fin 3 → ℂ)
    (e : (i : Fin 3) → Expansion compact 4 (kernelSection compact 4 (c i • u))) :
    (frameFromSections 4 (fun j =>
      if (![true, false, false] : Fin 3 → Bool) j then kernelSection compact 4 (c j • u)
      else evaluate compact 4 F (kernelSection compact 4 (c j • u)) (e j))).det = 0 :=
  evaluated_consecutive_frame_det_zero (by decide) compact 4 (by decide) F u c _ e

-- For the implemented realization, the SAME formula holds on actual output
-- content. Its supplier is calculated presentation identification, not an
-- assumed operator or an assumed decoded output label.
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor in
example (compact : Bool) (Index : Type*)
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : Drk.DRK.ClosureProposal Kernel (State compact Index))
    (hreal : Drk.DRK.Analytic.Realizes
      (Drk.FPL.GeneratedSectionPresentations.presentations compact Index) atTop P)
    (s : State compact Index) (i : Index) (r : ℂ)
    (hsection : (s.content i : Drk.FPL.GlobalReturnSuccessor.Section) =
      kernelSection compact 3 (r • s.direction)) :
    labelFromSection 3 ((P.successor s).content i : Drk.FPL.GlobalReturnSuccessor.Section) =
      r • (stateGenerator s).mulVec s.direction := by
  rw [Drk.FPL.ActualPresentationOperator.actual_content_pullback P hreal,
    hsection, labelFromSection_pullback compact 3 (by decide), Matrix.mulVec_smul]
