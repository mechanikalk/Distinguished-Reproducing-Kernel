import HilbertPolya.NativePersistentGram

/-!
A concrete packet of finite combinations of the actual noncompact kernel
sections. Its four content entries have paired positive kernel Gram weights
in the four return sectors and satisfy the full reproductive specification.
These section vectors are not arithmetic zero channels. The results test what
sector balance means on the same native carrier without adding an admission
condition or treating a monomial as an algebraic kernel-section combination.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HilbertPolya.BalancedCoherentPacket

open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
  Drk.FPL.KernelJetCarrier Drk.FPL.ReproductiveSpecificationSymmetry
  HilbertPolya.NativeReturnResolvent HilbertPolya.NativeCoherentMatching

/-- The actual section at the origin, not an added constant coordinate. -/
def originSection : sectionSpan false :=
  ⟨kernelSection false 3 0, Submodule.subset_span ⟨0, rfl⟩⟩

def centeredMarker (j : Fin 4) : sectionSpan false := marker false j - originSection

def evenX : sectionSpan false :=
  (1/2 : ℂ) • (centeredMarker 0 + centeredMarker 2)

def evenY : sectionSpan false :=
  (1/2 : ℂ) • (centeredMarker 1 + centeredMarker 3)

def oddX : sectionSpan false :=
  (1/2 : ℂ) • (centeredMarker 0 - centeredMarker 2)

def oddY : sectionSpan false :=
  (1/2 : ℂ) • (centeredMarker 1 - centeredMarker 3)

def content : Fin 4 → sectionSpan false := ![evenX, evenY, oddX, oddY]

/-- No added restriction: the same kernel, phase, anchor and actual sections. -/
def packet : State false (Fin 4) :=
  ⟨kernel false 3, 1, ![1, 0], content⟩

theorem packet_specification :
    Specification packet
      (gluedKernel false (Fin 4) packet,
        (gluedProposal false (Fin 4)).successor packet) := by
  apply actual_output_satisfies
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [packet]
  · norm_num [packet, Fin.sum_univ_two]

abbrev actualReturn : sectionSpan false →ₗ[ℂ] sectionSpan false :=
  returnOperator (seed false)

theorem packet_return : returnOperator packet = actualReturn := rfl

theorem origin_return : actualReturn originSection = originSection := by
  apply Subtype.ext
  change ((returnOperator (seed false) ⟨kernelSection false 3 0, _⟩) : Section) = _
  rw [returnOperator_kernelSection]
  simp [originSection]

theorem centered_return (j : Fin 4) :
    actualReturn (centeredMarker j) = centeredMarker (j+1) := by
  simp [centeredMarker, marker_transport, origin_return]

theorem evenX_return : actualReturn evenX = evenY := by
  simp only [evenX, map_smul, map_add, centered_return]
  rfl

theorem evenY_return : actualReturn evenY = evenX := by
  simp only [evenY, map_smul, map_add, centered_return]
  change (1/2 : ℂ) • (centeredMarker 2 + centeredMarker 0) = _
  rw [add_comm]
  rfl

theorem oddX_return : actualReturn oddX = oddY := by
  simp only [oddX, map_smul, map_sub, centered_return]
  rfl

theorem oddY_return : actualReturn oddY = -oddX := by
  simp only [oddY, map_smul, map_sub, centered_return]
  change (1/2 : ℂ) • (centeredMarker 2 - centeredMarker 0) = _
  simp only [oddX]
  module

/-- The coefficients of the four actual centered-section combinations. -/
def coefficientMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2;
    1/2, 0, -(1/2), 0; 0, 1/2, 0, -(1/2)]

theorem content_coefficients (i : Fin 4) :
    content i = ∑ j : Fin 4, coefficientMatrix i j • centeredMarker j := by
  fin_cases i <;>
    simp [content, coefficientMatrix, evenX, evenY, oddX, oddY,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] <;> module

/-- Kernel pairings after subtracting the actual origin section. -/
def centeredKernelGram : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => kernel false 3 (markerLabel i) (markerLabel j) -
    kernel false 3 (markerLabel i) 0 - kernel false 3 0 (markerLabel j) +
    kernel false 3 (0 : Vec) (0 : Vec)

def contentKernelGram : Matrix (Fin 4) (Fin 4) ℂ :=
  coefficientMatrix * centeredKernelGram * coefficientMatrix.conjTranspose

theorem centeredKernelGram_formula :
    centeredKernelGram =
      !![37/27, 0, -(61/125), 0; 0, 37/27, 0, -(61/125);
        -(61/125), 0, 37/27, 0; 0, -(61/125), 0, 37/27] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centeredKernelGram, markerLabel, kernel, overlap,
      Fin.sum_univ_two, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three]

/-- Literal kernel evaluation: both balanced pairs retain positive weight. -/
theorem contentKernelGram_formula :
    contentKernelGram = diagonal ![(1489/3375 : ℂ), 1489/3375,
      3136/3375, 3136/3375] := by
  rw [contentKernelGram, centeredKernelGram_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coefficientMatrix, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three]

theorem evenX_evaluation : (evenX : Section) (markerLabel 0) = 1489/3375 := by
  norm_num [evenX, centeredMarker, marker, originSection, markerLabel,
    kernelSection, kernel, overlap, Fin.sum_univ_two, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three]

theorem oddX_evaluation : (oddX : Section) (markerLabel 0) = 3136/3375 := by
  norm_num [oddX, centeredMarker, marker, originSection, markerLabel,
    kernelSection, kernel, overlap, Fin.sum_univ_two, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three]

theorem evenX_nonzero : evenX ≠ 0 := by
  intro h
  have he := congrArg (fun f : sectionSpan false => (f : Section) (markerLabel 0)) h
  change (evenX : Section) (markerLabel 0) = 0 at he
  rw [evenX_evaluation] at he
  norm_num at he

theorem oddX_nonzero : oddX ≠ 0 := by
  intro h
  have he := congrArg (fun f : sectionSpan false => (f : Section) (markerLabel 0)) h
  change (oddX : Section) (markerLabel 0) = 0 at he
  rw [oddX_evaluation] at he
  norm_num at he

theorem centeredMarker_split : evenX + oddX = centeredMarker 0 := by
  unfold evenX oddX
  module

/-- Explicit nonzero sections in all four genuine return sectors. -/
def sectorSection : Fin 4 → sectionSpan false :=
  ![evenX + evenY, oddX - Complex.I • oddY,
    evenX - evenY, oddX + Complex.I • oddY]

def sectorPhase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem sector_return (j : Fin 4) :
    actualReturn (sectorSection j) = sectorPhase j • sectorSection j := by
  fin_cases j <;>
    simp [sectorSection, sectorPhase, evenX_return, evenY_return,
      oddX_return, oddY_return, smul_add, smul_sub, smul_smul,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> module

theorem sector_evaluation (j : Fin 4) :
    (sectorSection j : Section) (markerLabel 0) =
      ![(1489/3375 : ℂ), 3136/3375, 1489/3375, 3136/3375] j := by
  fin_cases j <;>
    norm_num [sectorSection, evenX, evenY, oddX, oddY, centeredMarker,
      marker, originSection, markerLabel, kernelSection, kernel, overlap,
      Fin.sum_univ_two, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three]

theorem sector_nonzero (j : Fin 4) : sectorSection j ≠ 0 := by
  intro h
  have he := congrArg (fun f : sectionSpan false => (f : Section) (markerLabel 0)) h
  change (sectorSection j : Section) (markerLabel 0) = 0 at he
  rw [sector_evaluation] at he
  fin_cases j <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three] at he

end HilbertPolya.BalancedCoherentPacket
