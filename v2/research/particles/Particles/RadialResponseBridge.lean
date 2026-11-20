import Particles.RadialSelection
import HilbertPolya.DualFaceScaleIdentification

/-! The actual positive radial range embedded in the existing first-order
response carrier. The map is injective and intertwines the actual operators;
equal eigenvalue lists alone are not used as an operator identification.
The response labels are calculated jet labels, not physical masses.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Particles.RadialResponseBridge
open Matrix Particles.RadialSelection HilbertPolya.NativeRadialSymbol
open HilbertPolya.DualFaceScaleIdentification HilbertPolya.ResponseJet

def rateMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal (fun j => compactRateValue j.succ)

theorem rate_synthesis_matrix :
    compactRate * synthesisMatrix = synthesisMatrix * rateMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [compactRate, synthesisMatrix, radialEigenvectors, rateMatrix,
      compactRateValue, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ,
      Fin.succ, Matrix.cons_val]

def positiveRate : Positive →ₗ[ℂ] Positive :=
  positiveCoordinates.symm.toLinearMap.comp
    (rateMatrix.mulVecLin.comp positiveCoordinates.toLinearMap)

/-- The coordinate definition is exactly the restriction of compactRate. -/
theorem positiveRate_val (v : Positive) :
    (positiveRate v).val = compactRate.mulVec v.val := by
  change synthesisMatrix.mulVec (rateMatrix.mulVec (analysis v.val)) = _
  rw [Matrix.mulVec_mulVec, ← rate_synthesis_matrix, ← Matrix.mulVec_mulVec]
  exact congrArg compactRate.mulVec (synthesis_analysis v)

def graph : Positive →ₗ[ℂ] KernelScaleJet :=
  compactResponseGraph.comp positiveSector.subtype

theorem graph_injective : Function.Injective graph := by
  intro v w h
  exact Subtype.ext (compactResponseGraph_injective h)

/-- Same first-order response operator and same compact range. -/
theorem generator_graph (v : Positive) :
    kernelScaleGenerator (graph v) = graph (positiveRate v) := by
  change kernelScaleGenerator (compactResponseGraph v.val) =
    compactResponseGraph (positiveRate v).val
  rw [kernelScaleGenerator_compactGraph, positiveRate_val]

/-- The first component also intertwines the actual radial Casimir. -/
theorem casimir_graph_first (v : Positive) :
    kernelResponseCasimir (graph v).1 = (graph (positiveRadial v)).1 := by
  exact radialSynthesis_casimir v.val

abbrev eigenvector := positiveEigenvector

theorem eigenvector_val (j : Fin 3) :
    (eigenvector j).val = radialEigenColumn j.succ := by
  ext i
  simp [eigenvector, positiveEigenvector, positiveCoordinates, synthesis, synthesisMatrix,
    radialEigenColumn]

/-- Entire normalized jets, including their second component, agree. -/
theorem eigenvector_graph (j : Fin 3) :
    graph (eigenvector j) = kernelScaleJet (compactResponseLabel j.succ) := by
  change compactResponseGraph (eigenvector j).val = _
  rw [eigenvector_val]
  exact compactGraph_eq_kernelScaleJet j.succ

theorem eigenvector_ne_zero (j : Fin 3) : eigenvector j ≠ 0 :=
  positiveEigenvector_ne_zero j

theorem response_labels :
    (fun j : Fin 3 => compactResponseLabel j.succ) = ![3/2, 2, 5/2] := by
  ext j
  fin_cases j <;> norm_num [compactResponseLabel]

theorem positive_rates :
    (fun j : Fin 3 => compactRateValue j.succ) = ![1, 3/2, 2] := by
  ext j
  fin_cases j <;> norm_num [compactRateValue]

theorem response_casimir (j : Fin 3) :
    casimir (compactResponseLabel j.succ) = (spectralValue j : ℂ) := by
  rw [response_label_casimir]
  fin_cases j <;> norm_num [spectralValue]

end Particles.RadialResponseBridge
