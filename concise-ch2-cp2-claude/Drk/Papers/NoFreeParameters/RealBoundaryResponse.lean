import Drk.Papers.NoFreeParameters.RealMarkerJet
import Drk.Papers.NoFreeParameters.RealPrimitiveCarrier
import Drk.Papers.DistinguishedReproducingKernel.Analytic

/-!
The real compact/noncompact marker has zero tangential primitive carrier.
This combines the evaluated kernel derivative with the independently defined
metric-normal carrier. The compact calculation is on the direction sphere;
it does not posit an ideal boundary of real projective space.

The presentation bridge first identifies the entire section pointwise and
only then differentiates equal functions. No continuity of spatial decoding
or interchange of differentiation with a presentation limit is used.
Calculated marker limits remain explicit: Realizes alone does not choose a
kernel, a marker, or a nonzero primitive variation for an opaque proposal.
-/

noncomputable section
namespace Drk.FPL.RealBoundaryResponse

open Filter Topology Drk.DRK
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatial jet of the actual section, taken after its pointwise identification. -/
-- Review role: SUPPORT | RealBoundaryResponse.sectionJet
def sectionJet (f : E → ℝ) (q v : E) : ℝ :=
  deriv (fun t : ℝ => f ((1 / 2 : ℝ) • (q + t • v))) 0

/-- The real analogue of the actual complex primitive-carrier definition. -/
-- Review role: SUPPORT | RealBoundaryResponse.carrier
def carrier (f : E → ℝ) (q : E) : Submodule ℝ E :=
  RealPrimitiveCarrier.boundaryResponse q (sectionJet f q)

/-- For any real radial profile, a tangent variation leaves this section
constant. No regularity or exponent is needed for this zero derivative. -/
-- Review role: MAIN | RealBoundaryResponse.radial_sectionJet_tangent_zero
theorem radial_sectionJet_tangent_zero (profile : ℝ → ℝ) (q v : E)
    (hv : inner ℝ v q = 0) :
    sectionJet (fun x => profile (inner ℝ x ((1 / 2 : ℝ) • q))) q v = 0 := by
  have he : (fun t : ℝ => profile (inner ℝ ((1 / 2 : ℝ) • (q + t • v))
      ((1 / 2 : ℝ) • q))) = fun _ : ℝ => profile ((1 / 4 : ℝ) * inner ℝ q q) := by
    funext t
    congr 1
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, hv,
      mul_zero, add_zero]
    ring
  change deriv _ 0 = 0
  rw [he]
  exact deriv_const _ _

/-- The real obstruction is independent of the radial kernel's exponent,
normalization and compact/noncompact sign. -/
-- Review role: MAIN | RealBoundaryResponse.radial_carrier_eq_bot
theorem radial_carrier_eq_bot (profile : ℝ → ℝ) (q : E) :
    carrier (fun x => profile (inner ℝ x ((1 / 2 : ℝ) • q))) q = ⊥ :=
  RealPrimitiveCarrier.boundaryResponse_eq_bot_of_tangent_vanishing q _
    (radial_sectionJet_tangent_zero profile q)

/-- The spatial marker is fixed by the kernel itself, for either sign. -/
-- Review role: MAIN | RealBoundaryResponse.evaluated_carrier_eq_bot
theorem evaluated_carrier_eq_bot (compact : Bool) {q : E} (hq : ‖q‖ = 1) :
    carrier (fun x => RealMarkerJet.kernel compact x ((1 / 2 : ℝ) • q)) q = ⊥ := by
  apply RealPrimitiveCarrier.boundaryResponse_eq_bot_of_radial
    q _ (RealMarkerJet.coefficient compact)
  intro v
  change deriv (RealMarkerJet.markerCurve compact q v) 0 = _
  rw [RealMarkerJet.deriv_markerCurve compact hq v]
  simp [RealMarkerJet.markerJet, real_inner_comm]

section Limits

variable {I : Type*} (l : Filter I) [NeBot l]

/-- Two limits of the same evaluated sections identify the whole function. -/
-- Review role: BRIDGE | RealBoundaryResponse.section_eq_marker_of_limits
theorem section_eq_marker_of_limits (compact : Bool) (q : E)
    (stage : I → E → ℝ) (f : E → ℝ)
    (hf : ∀ x, Tendsto (fun j => stage j x) l (𝓝 (f x)))
    (hmarker : ∀ x, Tendsto (fun j => stage j x) l
      (𝓝 (RealMarkerJet.kernel compact x ((1 / 2 : ℝ) • q)))) :
    f = fun x => RealMarkerJet.kernel compact x ((1 / 2 : ℝ) • q) := by
  funext x
  exact tendsto_nhds_unique (hf x) (hmarker x)

/-- Pointwise identification is sufficient; the jet is not passed through a limit. -/
-- Review role: BRIDGE | RealBoundaryResponse.carrier_eq_bot_of_limits
theorem carrier_eq_bot_of_limits (compact : Bool) {q : E} (hq : ‖q‖ = 1)
    (stage : I → E → ℝ) (f : E → ℝ)
    (hf : ∀ x, Tendsto (fun j => stage j x) l (𝓝 (f x)))
    (hmarker : ∀ x, Tendsto (fun j => stage j x) l
      (𝓝 (RealMarkerJet.kernel compact x ((1 / 2 : ℝ) • q)))) :
    carrier f q = ⊥ := by
  rw [section_eq_marker_of_limits l compact q stage f hf hmarker]
  exact evaluated_carrier_eq_bot compact hq

variable {K S : Type*} [Zero K] [TopologicalSpace (K × S)]

/-- Apply the calculated real obstruction to the same actual Realizes output.
Only point evaluations of the section readout must be continuous. -/
-- Review role: BRIDGE | RealBoundaryResponse.realized_carrier_eq_bot
theorem realized_carrier_eq_bot (compact : Bool) {q : E} (hq : ‖q‖ = 1)
    (A : Analytic.Presentations S (K × S) I) (P : ClosureProposal K S)
    (hreal : Analytic.Realizes A l P) {s : S} {output : K × S}
    (hout : P.action s = some output) (readout : K × S → E → ℝ)
    (hcontinuous : ∀ x, Continuous (fun y => readout y x))
    (p : A.presentation s)
    (hmarker : ∀ x, Tendsto (fun j => readout (A.value s p j) x) l
      (𝓝 (RealMarkerJet.kernel compact x ((1 / 2 : ℝ) • q)))) :
    carrier (readout output) q = ⊥ := by
  exact carrier_eq_bot_of_limits l compact hq (fun j => readout (A.value s p j))
    (readout output)
    (fun x => ((hcontinuous x).tendsto output).comp ((hreal s output).mp hout p))
    hmarker

end Limits
end Drk.FPL.RealBoundaryResponse
