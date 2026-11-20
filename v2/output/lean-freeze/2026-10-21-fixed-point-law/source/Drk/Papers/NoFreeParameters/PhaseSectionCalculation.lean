import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor

/-!
Calculate how the carried determinant phase reaches the actual produced
sections of the existing CH2 / CP2 successor. The input kernel, coordinate
anchor and every axis section stay fixed as the stored phase varies.

The companion is reconstructed by the existing dimension-two constructor.
These calculations establish its phase-sensitive content and first spatial
jet; they do not identify an arbitrary presentation limit with this successor.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.PhaseSectionCalculation

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor CarriedAnchorFrame
open CommutatorSelection KernelJetCarrier KernelSectionTransport

/-- Change only the stored determinant phase of the existing axis candidate. -/
-- Review role: SUPPORT | PhaseSectionCalculation.phaseAxisCandidate
def phaseAxisCandidate (compact : Bool) (Index : Type*) (δ : ℂ)
    (r : Index → ℂ) : State compact Index :=
  { axisCandidate compact Index r with phase := δ }

/-- The carried phase supplies the two off-diagonal entries of the same return. -/
-- Review role: BRIDGE | PhaseSectionCalculation.coordinate_phase_return
theorem coordinate_phase_return (δ : ℂ) :
    sharedReturn δ ![1, 0] = (!![0, star δ; -δ, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sharedReturn, tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairBlock, companion]

/-- Unit phases keep these same kernel-section states admitted. -/
-- Review role: BRIDGE | PhaseSectionCalculation.phaseAxisCandidate_admitted
theorem phaseAxisCandidate_admitted (compact : Bool) (Index : Type*)
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    (gluedDomain compact Index).admitted (phaseAxisCandidate compact Index δ r) := by
  refine ⟨rfl, hδ, ?_⟩
  norm_num [phaseAxisCandidate, axisCandidate, sectionCandidate, Fin.sum_univ_two]

/-- The phase-sensitive content belongs to the very same exact-kernel pair output. -/
-- Review role: BRIDGE | PhaseSectionCalculation.phaseAxisCandidate_actual_output
theorem phaseAxisCandidate_actual_output (compact : Bool) (Index : Type*)
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    (gluedProposal compact Index).action (phaseAxisCandidate compact Index δ r) =
      some (kernel compact 3,
        gluedStep compact Index (phaseAxisCandidate compact Index δ r)) := by
  have hs := phaseAxisCandidate_admitted compact Index δ hδ r
  have hk := exact_kernel_return compact Index
    (phaseAxisCandidate compact Index δ r).phase
    (phaseAxisCandidate compact Index δ r).direction hs.2.1 hs.2.2
    (own_sector compact Index hs)
  change some (gluedKernel compact Index (phaseAxisCandidate compact Index δ r), _) = _
  simp only [gluedKernel, hk]

/-- The actual successor direction is transverse and contains the input phase. -/
-- Review role: BRIDGE | PhaseSectionCalculation.phaseAxisCandidate_successor_direction
theorem phaseAxisCandidate_successor_direction (compact : Bool) (Index : Type*)
    (δ : ℂ) (r : Index → ℂ) :
    ((gluedProposal compact Index).successor
      (phaseAxisCandidate compact Index δ r)).direction = ![0, -δ] := by
  change (sharedReturn δ ![1, 0]).mulVec ![1, 0] = _
  rw [coordinate_phase_return]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The very same action carries each axis label to its phase-dependent companion. -/
-- Review role: BRIDGE | PhaseSectionCalculation.phaseAxisCandidate_successor_content
theorem phaseAxisCandidate_successor_content (compact : Bool) (Index : Type*)
    (δ : ℂ) (r : Index → ℂ) (i : Index) :
    (((gluedProposal compact Index).successor
      (phaseAxisCandidate compact Index δ r)).content i : Section) =
      kernelSection compact 3 ![0, -(δ * r i)] := by
  change pullback (sharedReturn δ ![1, 0]) (kernelSection compact 3 ![r i, 0]) = _
  rw [pullback_section, coordinate_phase_return]
  congr 1
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Evaluate the produced sections on both branches without a scalar normalization. -/
-- Review role: BRIDGE | PhaseSectionCalculation.phaseAxisCandidate_successor_value
theorem phaseAxisCandidate_successor_value (compact : Bool) (Index : Type*)
    (δ : ℂ) (r : Index → ℂ) (i : Index) (z : Vec) :
    (((gluedProposal compact Index).successor
      (phaseAxisCandidate compact Index δ r)).content i : Section) z =
      if compact then (1 - z 1 * star (δ * r i)) ^ 3
      else ((1 + z 1 * star (δ * r i)) ^ 3)⁻¹ := by
  rw [phaseAxisCandidate_successor_content]
  cases compact <;>
    simp [kernelSection, kernel, overlap, Fin.sum_univ_two, sub_eq_add_neg]

/-- The same transverse first spatial jet detects the carried phase for either sign. -/
-- Review role: BRIDGE | PhaseSectionCalculation.phaseAxisCandidate_successor_spatial_jet
theorem phaseAxisCandidate_successor_spatial_jet (compact : Bool) (Index : Type*)
    (δ : ℂ) (r : Index → ℂ) (i : Index) :
    HasDerivAt (fun t : ℝ =>
      (((gluedProposal compact Index).successor
        (phaseAxisCandidate compact Index δ r)).content i : Section) ![0, (t : ℂ)])
      (-3 * star (δ * r i)) 0 := by
  have hid := (hasDerivAt_id (0 : ℂ)).mul_const (star (δ * r i))
  cases compact
  · have hd := (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add hid).pow 3).inv (by simp)
    have hreal := hd.comp_ofReal (z := (0 : ℝ))
    simpa [phaseAxisCandidate_successor_value] using hreal
  · have hd := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub hid).pow 3
    have hreal := hd.comp_ofReal (z := (0 : ℝ))
    simpa [phaseAxisCandidate_successor_value] using hreal

/-- Any nonzero retained axis label makes distinct phases distinguishable
in the produced section itself, rather than only in an auxiliary readout. -/
-- Review role: BRIDGE | PhaseSectionCalculation.phaseAxisCandidate_successor_content_injective
theorem phaseAxisCandidate_successor_content_injective (compact : Bool) (Index : Type*)
    (r : Index → ℂ) (i : Index) (hr : r i ≠ 0) :
    Function.Injective (fun δ : ℂ =>
      (((gluedProposal compact Index).successor
        (phaseAxisCandidate compact Index δ r)).content i : Section)) := by
  intro δ η heq
  dsimp only at heq
  have hd := phaseAxisCandidate_successor_spatial_jet compact Index δ r i
  have he := phaseAxisCandidate_successor_spatial_jet compact Index η r i
  rw [heq] at hd
  have hc : star (δ * r i) = star (η * r i) := by
    exact mul_left_cancel₀ (by norm_num : (-3 : ℂ) ≠ 0) (hd.unique he)
  exact mul_right_cancel₀ hr (star_injective hc)

end Drk.FPL.PhaseSectionCalculation
