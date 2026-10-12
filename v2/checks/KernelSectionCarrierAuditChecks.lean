import Drk.Papers.NoFreeParameters.KernelSectionCarrierAudit
import Drk.Papers.NoFreeParameters.SectionFrameReconstruction

noncomputable section
open Drk.FPL KernelJetCarrier KernelSectionCarrierAudit

-- The compact cubic kernel at the half-axis labels has the advertised
-- evaluation values and a strictly positive exact determinant.
example :
    sampleGram true = (!![1, 1, 1; 1, 125 / 64, 1; 1, 1, 125 / 64] :
      Matrix (Fin 3) (Fin 3) ℂ) ∧
      (sampleGram true).det = (3721 / 4096 : ℂ) := by
  exact ⟨sampleGram_eq true, sampleGram_det true⟩

-- The noncompact calculation uses the SAME three interior points, with
-- the inverse-cubic diagonal and its different positive determinant.
example :
    sampleGram false = (!![1, 1, 1; 1, 64 / 27, 1; 1, 1, 64 / 27] :
      Matrix (Fin 3) (Fin 3) ℂ) ∧
      (sampleGram false).det = (1369 / 729 : ℂ) := by
  exact ⟨sampleGram_eq false, sampleGram_det false⟩

-- A linear relation vanishing just on the genuine ball has all three
-- coefficients zero. The proof uses interior evaluations, not extrapolation.
example (compact : Bool) (c : Fin 3 → ℂ)
    (h : ∑ i, c i • (fun z : {z : Vec // ∑ j, Complex.normSq (z j) < 1} =>
      kernelSection compact 3 (probe i) z.val) = 0) : ∀ i, c i = 0 := by
  exact Fintype.linearIndependent_iff.mp (ball_sections_linearIndependent compact) c h

-- Spatial label decoding is not an identification of section vectors with
-- the two coordinates: the nonzero constant origin section decodes to zero.
example (compact : Bool) :
    (kernelSection compact 3 (0 : Vec) : Vec → ℂ) ≠ 0 ∧
      SectionFrameReconstruction.labelFromSection 3 (kernelSection compact 3 (0 : Vec)) = 0 := by
  refine ⟨?_, SectionFrameReconstruction.labelFromSection_kernelSection compact 3 (by decide) 0⟩
  intro h
  have hz := congrFun h (0 : Vec)
  norm_num [kernelSection] at hz

#print axioms probes_inside_ball
#print axioms sampleGram_eq
#print axioms sampleGram_det
#print axioms sampleGram_det_re_pos
#print axioms sections_linearIndependent
#print axioms ball_sections_linearIndependent
