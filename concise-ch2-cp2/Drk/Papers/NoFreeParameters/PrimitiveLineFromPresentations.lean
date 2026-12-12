import Drk.Papers.NoFreeParameters.ScalarReadoutNaturality
import Drk.Papers.DistinguishedReproducingKernel.SpecificationSymmetry

/-!
Construct the line from a scalar first variation of the actual realized output.

Allowed-presentation transport is pushed through the common limit first.
Only the resulting scalar function is differentiated. Riesz representation
then derives the rank-one line and its invariance, including a possible
orientation reversal. No derivative of a presentation stage is used.

This is not an assertion that the full datum supplies the chart, boundary
scalar readout, affine scalar transport, differentiability, or nonzero curve
response. Those are the remaining actual construction calculations. The
equivariant chart at zero includes full-input fixedness, as exposed by
ScalarReadoutNaturality.chart_origin_fixed. The input-line endpoint concerns V;
the produced-line endpoints instead require decode/W to be the actual primitive
carrier. An outward normal or exterior volume line cannot replace that carrier.
-/

noncomputable section
namespace Drk.FPL.PrimitiveLineFromPresentations

open Drk.DRK Filter Topology

variable {G Kernel State I V : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)] [T2Space (Kernel × State)]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Rank and line invariance follow from actual scalar response and calculated
presentation transport. The action and output used by both are identical. -/
-- Review role: MAIN | PrimitiveLineFromPresentations.line_of_actual_scalar_curve
theorem line_of_actual_scalar_curve
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (rho : G → V ≃ₗᵢ[ℝ] V)
    (stateEquiv : G → State ≃ State)
    (outputEquiv : G → (Kernel × State) ≃ₜ (Kernel × State))
    (presentationEquiv : ∀ g s, A.presentation s ≃ A.presentation (stateEquiv g s))
    (hvalue : ∀ g s p i, A.value (stateEquiv g s) (presentationEquiv g s p) i =
      outputEquiv g (A.value s p i))
    (chart : V → State) (F : V → Kernel × State)
    (hF : ∀ z, P.action (chart z) = some (F z))
    (hchart : ∀ g z, chart (rho g z) = stateEquiv g (chart z))
    (scalar : Kernel × State → ℝ) (a b : G → ℝ) (ha : ∀ g, a g ≠ 0)
    (hscalar : ∀ g y, scalar (outputEquiv g y) = a g * scalar y + b g)
    (r : V →L[ℝ] ℝ) (hr : HasFDerivAt (fun z => scalar (F z)) r 0)
    (curve : ℝ → V) (v : V) (hbase : curve 0 = 0)
    (hcurve : HasDerivAt curve v 0) (c : ℝ) (hc : c ≠ 0)
    (hresponse : HasDerivAt (fun t => scalar (F (curve t))) c 0) :
    Module.finrank ℝ (ScalarResponse.absorber r) = 1 ∧
      BoundaryInvariantLine.Invariant (fun g => (rho g).toLinearEquiv)
        (ScalarResponse.absorber r) := by
  apply ScalarReadoutNaturality.line_of_specified_scalar_curve
    (fun s y => A.StableAt l s y) (fun hx hy => A.stable_unique l hx hy)
    rho (fun g => stateEquiv g) (fun g => outputEquiv g)
    (fun g _ _ hy =>
      (A.stableAt_transport_iff l (stateEquiv g) (outputEquiv g)
        (presentationEquiv g) (hvalue g)).mpr hy)
    chart F (fun z => (hreal (chart z) (F z)).mp (hF z)) hchart
    scalar a b ha hscalar r hr curve v hbase hcurve c hc hresponse

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Construct the line in the actual produced response carrier W, not merely
in the input parameter space V. Its nonzero vector is the derivative of the
same decoded output along the direction selected by its scalar response. -/
-- Review role: MAIN | PrimitiveLineFromPresentations.output_line_of_actual_scalar_curve
theorem output_line_of_actual_scalar_curve
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (rho : G → V ≃ₗᵢ[ℝ] V) (tau : G → W ≃L[ℝ] W)
    (stateEquiv : G → State ≃ State)
    (outputEquiv : G → (Kernel × State) ≃ₜ (Kernel × State))
    (presentationEquiv : ∀ g s, A.presentation s ≃ A.presentation (stateEquiv g s))
    (hvalue : ∀ g s p i, A.value (stateEquiv g s) (presentationEquiv g s p) i =
      outputEquiv g (A.value s p i))
    (chart : V → State) (F : V → Kernel × State)
    (hF : ∀ z, P.action (chart z) = some (F z))
    (hchart : ∀ g z, chart (rho g z) = stateEquiv g (chart z))
    (decode : Kernel × State → W)
    (hdecode : ∀ g y, decode (outputEquiv g y) = tau g (decode y))
    (scalar : W →L[ℝ] ℝ) (a b : G → ℝ) (ha : ∀ g, a g ≠ 0)
    (hscalar : ∀ g y, scalar (decode (outputEquiv g y)) =
      a g * scalar (decode y) + b g)
    (T : V →L[ℝ] W) (hT : HasFDerivAt (fun z => decode (F z)) T 0)
    (curve : ℝ → V) (v : V) (hbase : curve 0 = 0)
    (hcurve : HasDerivAt curve v 0) (c : ℝ) (hc : c ≠ 0)
    (hresponse : HasDerivAt (fun t => scalar (decode (F (curve t)))) c 0) :
    Module.finrank ℝ (ScalarReadoutNaturality.outputLine T scalar) = 1 ∧
      BoundaryInvariantLine.Invariant (fun g => (tau g).toLinearEquiv)
        (ScalarReadoutNaturality.outputLine T scalar) := by
  apply ScalarReadoutNaturality.output_line_of_specified_scalar_curve
    (fun s y => A.StableAt l s y) (fun hx hy => A.stable_unique l hx hy)
    rho tau (fun g => stateEquiv g) (fun g => outputEquiv g)
    (fun g _ _ hy =>
      (A.stableAt_transport_iff l (stateEquiv g) (outputEquiv g)
        (presentationEquiv g) (hvalue g)).mpr hy)
    chart F (fun z => (hreal (chart z) (F z)).mp (hF z)) hchart
    decode hdecode scalar a b ha hscalar T hT curve v hbase hcurve c hc hresponse

variable [Zero State]

/-- On an admitted reproductive chart, exact output existence and the produced
state are supplied by the same branch, not an independently chosen function F.
This applies at any event admitting such a chart. The decoded scalar witness
is still a construction obligation; reproduction alone does not supply it. -/
-- Review role: MAIN | PrimitiveLineFromPresentations.output_line_of_reproductive_scalar_curve
theorem output_line_of_reproductive_scalar_curve
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (rho : G → V ≃ₗᵢ[ℝ] V) (tau : G → W ≃L[ℝ] W)
    (stateEquiv : G → State ≃ State)
    (outputEquiv : G → (Kernel × State) ≃ₜ (Kernel × State))
    (presentationEquiv : ∀ g s, A.presentation s ≃ A.presentation (stateEquiv g s))
    (hvalue : ∀ g s p i, A.value (stateEquiv g s) (presentationEquiv g s p) i =
      outputEquiv g (A.value s p i))
    (chart : V → State) (hadm : ∀ z, D.admitted (chart z))
    (hchart : ∀ g z, chart (rho g z) = stateEquiv g (chart z))
    (decode : Kernel × State → W)
    (hdecode : ∀ g y, decode (outputEquiv g y) = tau g (decode y))
    (scalar : W →L[ℝ] ℝ) (a b : G → ℝ) (ha : ∀ g, a g ≠ 0)
    (hscalar : ∀ g y, scalar (decode (outputEquiv g y)) =
      a g * scalar (decode y) + b g)
    (T : V →L[ℝ] W)
    (hT : HasFDerivAt (fun z => decode (P.kernel, P.successor (chart z))) T 0)
    (curve : ℝ → V) (v : V) (hbase : curve 0 = 0)
    (hcurve : HasDerivAt curve v 0) (c : ℝ) (hc : c ≠ 0)
    (hresponse : HasDerivAt
      (fun t => scalar (decode (P.kernel, P.successor (chart (curve t))))) c 0) :
    Module.finrank ℝ (ScalarReadoutNaturality.outputLine T scalar) = 1 ∧
      BoundaryInvariantLine.Invariant (fun g => (tau g).toLinearEquiv)
        (ScalarReadoutNaturality.outputLine T scalar) := by
  apply output_line_of_actual_scalar_curve A l P hreal rho tau stateEquiv outputEquiv
    presentationEquiv hvalue chart (fun z => (P.kernel, P.successor (chart z)))
    _ hchart decode hdecode scalar a b ha hscalar T hT
    curve v hbase hcurve c hc hresponse
  intro z
  obtain ⟨s, hs⟩ := B.continues (hadm z)
  simpa only [P.successor_of_output hs.2.1] using hs.2.1

end Drk.FPL.PrimitiveLineFromPresentations
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
