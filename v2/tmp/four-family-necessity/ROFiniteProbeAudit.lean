import Drk.Papers.NoFreeParameters.RealPrimitiveReturn
import Drk.Papers.NoFreeParameters.KernelGeometryCover
import Drk.Papers.NoFreeParameters.OctonionicEvaluationPresentationExclusion

noncomputable section
namespace Drk.FPL.ROFiniteProbeAudit

open KernelGeometryCover

theorem kernel_nonconstant_of_metric
    {X V : Type*} [MetricSpace X] [Zero X] [Nontrivial X]
    (K : X → X → V) (readout : V → V → V → V → ℝ)
    (hmetric : MetricFromKernel K readout) :
    ∃ x y, K x y ≠ K 0 0 := by
  by_contra h
  push_neg at h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  apply hx
  apply dist_eq_zero.mp
  calc
    dist x 0 = readout (K 0 0) (K 0 0) (K 0 0) (K 0 0) := by
      rw [hmetric x 0, h x x, h x 0, h 0 x]
    _ = dist (0 : X) 0 := (hmetric 0 0).symm
    _ = 0 := dist_self _

theorem no_native_return_of_kernel_metric
    {m : ℕ} [Nontrivial (Fin m → ℝ)] {V : Type*}
    (K : (Fin m → ℝ) → (Fin m → ℝ) → V)
    (readout : V → V → V → V → ℝ)
    (hmetric : MetricFromKernel K readout)
    (q : Fin m → ℝ) (ell : (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    ¬ ∀ x y, K
      ((PrimitiveGeneratorContraction.bracketOperator
        (RealPrimitiveReturn.coordinateBracket q) ell).mulVec x)
      ((PrimitiveGeneratorContraction.bracketOperator
        (RealPrimitiveReturn.coordinateBracket q) ell).mulVec y) = K x y :=
  RealPrimitiveReturn.no_return_of_zero_bracket
    (RealPrimitiveReturn.coordinateBracket q)
    (RealPrimitiveReturn.coordinateBracket_zero q) ell K
    (kernel_nonconstant_of_metric K readout hmetric)

open Drk.DRK Filter Topology
open OctonionicEvaluationPresentationExclusion

theorem no_admitted_negative_packet
    {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ClosureProposal Kernel S) (D : P.AdmittedDomain)
    (A : Analytic.Presentations S
      ((OctonionicEvaluationReproduction.Ball → H →L[ℝ]
        OctonionicEvaluationReproduction.Value) × S) I)
    (l : Filter I) [NeBot l]
    (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    (hpacket : packetEnergy P.kernel < 0) {s : S} : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, _, hout⟩ := D.prior hs
  exact (not_lt_of_ge
    (actual_output_packetEnergy_nonneg P A l hreal hout)) hpacket

#print axioms kernel_nonconstant_of_metric
#print axioms no_native_return_of_kernel_metric
#print axioms no_admitted_negative_packet

end Drk.FPL.ROFiniteProbeAudit
