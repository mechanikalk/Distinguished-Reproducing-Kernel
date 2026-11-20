import Drk.Papers.NoFreeParameters.ActualHorizontalResponse

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL Matrix KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualBoundaryJetDescent ActualRelativePhaseGenerator
open ActualHorizontalResponse

-- The admitted response is read from the literal marker, rather than
-- defined as a line. The independently specified absorber is then exhaustive.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    (v ∈ (boundaryResponse hs).admitted ↔ actualJet s v = 0) ∧
      (boundaryResponse hs).C7 :=
  ⟨mem_horizontalCarrier_iff_actualJet_zero hs v, boundaryResponse_c7 hs⟩

-- The actual comparison maps every horizontal response onto the absorber;
-- no separately supplied action formula or channel containment is required.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    (horizontalCarrier s).map (comparison s t).mulVecLin =
      Submodule.span ℂ {s.direction} := comparison_image_eq_absorber hs t

-- Differentiation applies to an arbitrary zero-direction of the marker,
-- not merely to the two real basis vectors calculated in the supplier.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec} (hv : actualJet s v = 0) :
    HasDerivAt (fun t : ℝ => (comparison s t).mulVec v) (-Complex.I • v) 0 :=
  comparison_horizontal_derivative hs
    ((mem_horizontalCarrier_iff_actualJet_zero hs v).mpr hv)

-- The actual derivative supplies the second real generator. This states
-- the generated-orbit interpretation without changing the scalar structure.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    (horizontalCarrier s).restrictScalars ℝ =
      Submodule.span ℝ {s.direction,
        deriv (fun t : ℝ => (comparison s t).mulVec s.direction) 0} :=
  horizontalCarrier_eq_real_velocity_span hs

-- The canonical kernel-horizontal carrier has the actual produced
-- basepoint. The Euclidean coordinate equivalence changes only the normed
-- presentation, avoiding an incompatible inner product on the function type.
example {compact : Bool} {Index : Type*} (s : State compact Index) :
    (horizontalCarrier s).map euclideanCoordinates.toLinearMap =
      KernelBoundaryResponse.horizontal (euclideanCoordinates (producedAnchor s)) :=
  horizontalCarrier_eq_kernel_horizontal s

-- Whole indexed content remains present at every event; no orbit seed,
-- new admission restriction or repeated C7 premise is needed.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (n : ℕ) :
    let x := ((gluedProposal compact Index).successor^[n]) s
    ∃ hx : GluedAdmitted compact Index x, (boundaryResponse hx).C7 ∧
      ∀ v ∈ horizontalCarrier x,
        HasDerivAt (fun t : ℝ => (comparison x t).mulVec v) (-Complex.I • v) 0 :=
  recursive_horizontal_response hs n

#print axioms mem_horizontalCarrier_iff_actualJet_zero
#print axioms horizontalCarrier_eq_kernel_horizontal
#print axioms horizontalCarrier_eq_entering_line
#print axioms actualJet_zero_iff_entering_line
#print axioms boundaryResponse_c7
#print axioms horizontalCarrier_singleChannel
#print axioms comparison_on_horizontal
#print axioms comparison_preserves_horizontal
#print axioms comparison_mem_absorber
#print axioms comparison_image_eq_absorber
#print axioms comparison_horizontal_derivative
#print axioms comparison_derivative_preserves_horizontal
#print axioms horizontalCarrier_eq_real_velocity_span
#print axioms recursive_horizontal_response
