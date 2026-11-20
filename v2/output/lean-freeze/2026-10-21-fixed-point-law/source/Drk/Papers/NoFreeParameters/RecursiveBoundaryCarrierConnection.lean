import Drk.Papers.NoFreeParameters.ActualHorizontalResponse
import Drk.Papers.NoFreeParameters.ActualPrimitiveCarrierIdentification
import Drk.Papers.NoFreeParameters.SpecifiedPrimitiveResponse
import Drk.Papers.NoFreeParameters.RecursiveComplexCoverage

/-!
Connect the independently defined boundary carriers to the SAME specified
output and every event of its realized recursive history. The horizontal
carrier comes from the actual marker's jet nullspace; the primitive carrier
comes from its tangential metric normal. Their equality with the generated
channels is now supplied by existing geometric calculations, not assumed as
future detection or as confinement of all whole-state variations.

These are implemented-family connections on both kernel signs. They do not
replace the primitive real line by a complex line, or the relative phase
comparison by the one-step quarter return. Arbitrary indexed content remains
in the reproduced states.
-/

noncomputable section
namespace Drk.FPL.RecursiveBoundaryCarrierConnection

open Drk.DRK Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier ReproductiveSpecificationSymmetry ActualBoundaryJetDescent
open ActualPhaseResponseLine ActualRelativePhaseGenerator
open ProducedBoundaryResponse
open ProducedPrimitivePresentationTransport GeneratedSectionPresentations
open scoped ActualStateTopology

variable {compact : Bool} {Index : Type*}

/-- Identify the specified marker before taking its jet. Its horizontal
nullspace is the calculated entering line, without a derivative-limit rule. -/
-- Review role: MAIN | RecursiveBoundaryCarrierConnection.specified_marker_horizontal
theorem specified_marker_horizontal
    (F : State compact (Option Index) → Kernel × State compact (Option Index))
    (hF : ∀ s, GluedAdmitted compact (Option Index) s → Specification s (F s))
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (v : Vec) :
    deriv (fun t : ℝ =>
      ((F (ActualBoundaryMarker.enrich s)).2.content none : Section)
        ((1 / 2 : ℂ) • (producedAnchor s + t • v))) 0 = 0 ↔
      v ∈ Submodule.span ℂ {s.direction} := by
  rw [SpecifiedPrimitiveResponse.specified_marker_jet F hF hs]
  exact ActualHorizontalResponse.actualJet_zero_iff_entering_line hs v

/-- The same generated presentations identify the actual successor at every
event. Renewed admission then supplies both boundary-channel equalities and
the actual carrier-preserving relative action, with no new response premise. -/
-- Review role: MAIN | RecursiveBoundaryCarrierConnection.realized_recursive_carriers
theorem realized_recursive_carriers
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (n : ℕ) :
    let x := (P.successor^[n]) s
    P.action x = some (kernel compact 3, (P.successor^[n + 1]) s) ∧
      ActualHorizontalResponse.horizontalCarrier x = Submodule.span ℂ {x.direction} ∧
      ActualPrimitiveCarrierIdentification.boundaryResponse x = responseLine x ∧
      Exhaustion.SingleChannel (ActualPrimitiveCarrierIdentification.boundaryResponse x) ∧
      responseVector x ≠ 0 ∧
      ∀ v ∈ ActualHorizontalResponse.horizontalCarrier x, ∀ t : ℝ,
        (comparison x t).mulVec v = Complex.exp (-((t : ℂ) * Complex.I)) • v := by
  dsimp only
  have hsucc : P.successor = (gluedProposal compact Index).successor :=
    funext (ActualPresentationOperator.successor_of_generated_limits P hreal)
  have hn : GluedAdmitted compact Index ((P.successor^[n]) s) := by
    rw [hsucc]
    exact RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs n
  exact ⟨(RecursiveComplexCoverage.realized_recursive_jet_certificate
      compact Index P hreal hs n).1,
    ActualHorizontalResponse.horizontalCarrier_eq_entering_line hn,
    ActualPrimitiveCarrierIdentification.boundaryResponse_eq_responseLine hn,
    ActualPrimitiveCarrierIdentification.boundaryResponse_singleChannel hn,
    (response_nonzero_and_rank_one hn).1,
    fun _ hv t => ActualHorizontalResponse.comparison_on_horizontal hn hv t⟩

/-- The literal marker readout in every realized successor exhausts the
independently defined tangential-normal carrier at that event's input. -/
-- Review role: MAIN | RecursiveBoundaryCarrierConnection.realized_recursive_primitive_readout
theorem realized_recursive_primitive_readout
    (P : ClosureProposal Kernel (State compact (Option Index)))
    (hreal : Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (n : ℕ) :
    lineReadout (kernel compact 3, (P.successor^[n + 1]) (ActualBoundaryMarker.enrich s)) =
      ActualPrimitiveCarrierIdentification.boundaryResponse
        (((gluedProposal compact Index).successor^[n]) s) := by
  have hn : GluedAdmitted compact Index (((gluedProposal compact Index).successor^[n]) s) :=
    RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs n
  rw [lineReadout, recursive_primitiveReadout P hreal hs n]
  exact (ActualPrimitiveCarrierIdentification.boundaryResponse_eq_primitiveSpan hn).symm

/-- Complete specification also supplies the carrier identification through
the entire history, with its own returned kernels rather than an added kernel
or carrier equation. -/
-- Review role: MAIN | RecursiveBoundaryCarrierConnection.specified_history_carriers
theorem specified_history_carriers
    (history : ℕ → State compact Index) (returned : ℕ → Kernel)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1))) (n : ℕ) :
    returned n = kernel compact 3 ∧
      ActualHorizontalResponse.horizontalCarrier (history n) =
        Submodule.span ℂ {(history n).direction} ∧
      ActualPrimitiveCarrierIdentification.boundaryResponse (history n) =
        responseLine (history n) ∧
      responseVector (history n) ≠ 0 := by
  have hs := (hstep n).1
  exact ⟨(ConstructedUniqueness.history_kernel_and_admission history returned hstep n).1,
    ActualHorizontalResponse.horizontalCarrier_eq_entering_line hs,
    ActualPrimitiveCarrierIdentification.boundaryResponse_eq_responseLine hs,
    (response_nonzero_and_rank_one hs).1⟩

/-- Join the formerly separate admission, generator, and carrier suppliers
on this proposal's own recursive history. Prior production identifies its
maintained kernel; the two actual boundary carriers and horizontal C7 are
then conclusions, not hypotheses of the history certificate. -/
-- Review role: MAIN | RecursiveBoundaryCarrierConnection.realized_admitted_history
theorem realized_admitted_history
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {s : State compact Index} (hs : D.admitted s)
    (hcarry : GluedAdmitted compact Index s) (n : ℕ) :
    let x := (P.successor^[n]) s
    P.kernel = kernel compact 3 ∧
      D.Transition x ((P.successor^[n + 1]) s) ∧
      (stateGenerator x).trace = 0 ∧
      stateGenerator x * stateGenerator x = (-1 : ℂ) • 1 ∧
      ActualHorizontalResponse.horizontalCarrier x = Submodule.span ℂ {x.direction} ∧
      (∃ hx : GluedAdmitted compact Index x,
        (ActualHorizontalResponse.boundaryResponse hx).C7) ∧
      ActualPrimitiveCarrierIdentification.boundaryResponse x = responseLine x ∧
      Exhaustion.SingleChannel (ActualPrimitiveCarrierIdentification.boundaryResponse x) ∧
      responseVector x ≠ 0 := by
  dsimp only
  have hsucc : P.successor = (gluedProposal compact Index).successor :=
    funext (ActualPresentationOperator.successor_of_generated_limits P hreal)
  have hn : GluedAdmitted compact Index ((P.successor^[n]) s) := by
    rw [hsucc]
    exact RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hcarry n
  have hc := RecursiveComplexCoverage.realized_admitted_recursive_certificate
    compact Index P hreal D B hs hcarry n
  have hb := realized_recursive_carriers P hreal hcarry n
  exact ⟨hc.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
    hb.2.1, ⟨hn, ActualHorizontalResponse.boundaryResponse_c7 hn⟩,
    hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩

/-- The implemented history supplies its own presentations, branch and
carriage. No scalar, trace, quadratic, exhaustion, or carrier-identity
premise is requested again for the constructor. -/
-- Review role: MAIN | RecursiveBoundaryCarrierConnection.actual_admitted_history
theorem actual_admitted_history
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (n : ℕ) :
    let P := gluedProposal compact Index
    let x := (P.successor^[n]) s
    P.kernel = kernel compact 3 ∧
      (gluedDomain compact Index).Transition x ((P.successor^[n + 1]) s) ∧
      (stateGenerator x).trace = 0 ∧
      stateGenerator x * stateGenerator x = (-1 : ℂ) • 1 ∧
      ActualHorizontalResponse.horizontalCarrier x = Submodule.span ℂ {x.direction} ∧
      (∃ hx : GluedAdmitted compact Index x,
        (ActualHorizontalResponse.boundaryResponse hx).C7) ∧
      ActualPrimitiveCarrierIdentification.boundaryResponse x = responseLine x ∧
      Exhaustion.SingleChannel (ActualPrimitiveCarrierIdentification.boundaryResponse x) ∧
      responseVector x ≠ 0 :=
  realized_admitted_history (gluedProposal compact Index)
    (presentations_realize compact Index) (gluedDomain compact Index)
    (glued_branch compact Index) hs hs n

end Drk.FPL.RecursiveBoundaryCarrierConnection
