import HilbertPolya.NativeCoherentMatching
import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry

/-!
Four sections of the actual compact or noncompact maintained kernel form a
nonsingular Gram matrix, and the actual reproductive return preserves it.
The same sections are the retained content of a state satisfying the full
reproductive specification. The four-dimensional section span is distinct
from the already selected two-dimensional geometric label carrier.
-/
noncomputable section
namespace HilbertPolya.NativePersistentGram

open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
  Drk.FPL.KernelJetCarrier Drk.FPL.ReproductiveSpecificationSymmetry
  HilbertPolya.NativeReturnResolvent HilbertPolya.NativeCoherentMatching

/-- The four actual consecutive markers, retained simultaneously. -/
def packet (compact : Bool) : State compact (Fin 4) :=
  ⟨kernel compact 3, 1, ![1, 0], marker compact⟩

/-- This packet satisfies every clause of the full reproductive rule. -/
theorem packet_specification (compact : Bool) :
    Specification (packet compact)
      (gluedKernel compact (Fin 4) (packet compact),
        (gluedProposal compact (Fin 4)).successor (packet compact)) := by
  apply actual_output_satisfies
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [packet]
  · norm_num [packet, Fin.sum_univ_two]

/-- The actual full-rule packet cyclically permutes these same sections. -/
theorem packet_marker_transport (compact : Bool) (j : Fin 4) :
    returnOperator (packet compact) (marker compact j) = marker compact (j+1) :=
  marker_transport compact j

/-- Literal maintained-kernel evaluations on the actual marker labels. -/
def gram (compact : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => kernel compact 3 (markerLabel i) (markerLabel j)

theorem gram_formula (compact : Bool) :
    gram compact = if compact then
      !![125/64, 1, 27/64, 1;
        1, 125/64, 1, 27/64;
        27/64, 1, 125/64, 1;
        1, 27/64, 1, 125/64]
    else
      !![64/27, 1, 64/125, 1;
        1, 64/27, 1, 64/125;
        64/125, 1, 64/27, 1;
        1, 64/125, 1, 64/27] := by
  ext i j
  cases compact <;> fin_cases i <;> fin_cases j <;>
    norm_num [gram, markerLabel, kernel, overlap, Fin.sum_univ_two, map_ofNat]

/-- Applying the actual return to every retained section preserves the
entire Gram matrix, not only its determinant. -/
theorem gram_cyclic (compact : Bool) (i j : Fin 4) :
    gram compact (i+1) (j+1) = gram compact i j := by
  rw [gram_formula]
  cases compact <;> fin_cases i <;> fin_cases j <;> rfl

private theorem cyclic_det (a b : ℂ) :
    (!![a, 1, b, 1; 1, a, 1, b; b, 1, a, 1; 1, b, 1, a]).det =
      (a+b+2)*(a+b-2)*(a-b)^2 := by
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    !![a, 1, b, 1; 1, a, 1, b; b, 1, a, 1; 1, b, 1, a]
  change A.det = _
  have h0 : A.submatrix Fin.succ (0 : Fin 4).succAbove =
      !![a, 1, b; 1, a, 1; b, 1, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : A.submatrix Fin.succ (1 : Fin 4).succAbove =
      !![1, 1, b; b, a, 1; 1, 1, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : A.submatrix Fin.succ (2 : Fin 4).succAbove =
      !![1, a, b; b, 1, 1; 1, b, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h3 : A.submatrix Fin.succ (3 : Fin 4).succAbove =
      !![1, a, 1; b, 1, a; 1, b, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, h0, h1, h2, h3]
  simp only [Matrix.det_fin_three]
  simp [A]
  ring

theorem gram_det (compact : Bool) :
    (gram compact).det = if compact then (252105/65536 : ℂ)
      else 1930373252448256/129746337890625 := by
  rw [gram_formula]
  cases compact <;> norm_num [cyclic_det]

/-- Reproduction thus preserves a nonsingular four-section Gram matrix on
each selected geometry. This is not a four-dimensional geometric base. -/
theorem gram_det_ne_zero (compact : Bool) : (gram compact).det ≠ 0 := by
  rw [gram_det]
  cases compact <;> norm_num

end HilbertPolya.NativePersistentGram
