import Drk.Papers.NoFreeParameters.ProducedPhaseCharacter

/-!
The actual produced-content phase readout has transport-invariant fibers.
Its evaluated determinant character is nonzero, so equal readouts remain
equal after the same full input transport, and unequal readouts remain
unequal. The statement concerns equality of readouts, not equality or
fixedness of whole inputs, produced anchors, or primitive covectors.

The finite generated presentations already have the exact actual value, so
their scalar readouts obey the fiber law at every stage and for every allowed
expansion. The same law holds for any proposal realizing this SAME family at
its identified successor limits. It is not a claim about arbitrary analytic
families or quaternionic/octonionic input actions. Recursive statements keep
the actual constructor's whole retained content at every event.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ProducedPhaseFiberTransport

open Matrix Filter GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ActualSuccessorCovariance ActualBoundaryMarker ProducedPhaseReconstruction
open ProducedPhaseCharacter

variable {compact : Bool} {Index : Type*}

/-- Apply the same consecutive-event decoder to one actual finite expansion,
retaining the entering anchor and every prior indexed content slot. -/
-- Review role: SUPPORT | ProducedPhaseFiberTransport.finitePhase
def finitePhase (s : State compact Index)
    (p : GeneratedSectionPresentations.Presentation (enrich s)) : ℂ :=
  phaseFromProduced s.direction (1 / 2 : ℂ)
    (((GeneratedSectionPresentations.value (enrich s) p).2).content none : Section)

/-- Exact finite evaluation identifies this scalar before any limit is taken.
The proof uses the evaluated expansion equation, not a fiber hypothesis. -/
-- Review role: BRIDGE | ProducedPhaseFiberTransport.finitePhase_eq_decoded
theorem finitePhase_eq_decoded (s : State compact Index)
    (p : GeneratedSectionPresentations.Presentation (enrich s)) :
    finitePhase s p = decodedPhase s := by
  rw [finitePhase, GeneratedSectionPresentations.value_eq_actual_output]
  rfl

/-- The same input unitary gives the same determinant multiplier for ANY
allowed expansions at the original and transported input, at each exact
finite stage. No choice of presentation affects the scalar law. -/
-- Review role: MAIN | ProducedPhaseFiberTransport.finitePhase_transport
theorem finitePhase_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (p : GeneratedSectionPresentations.Presentation (enrich s))
    (q : GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U s))) :
    finitePhase (transportState compact Index U s) q = U.det * finitePhase s p := by
  rw [finitePhase_eq_decoded, finitePhase_eq_decoded]
  exact decodedPhase_transport U hU hs

/-- The calculated nonzero determinant multiplier preserves exactly the
fibers of the actual produced phase, without fixing the individual inputs. -/
-- Review role: MAIN | ProducedPhaseFiberTransport.decodedPhase_fiber_transport_iff
theorem decodedPhase_fiber_transport_iff (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t) :
    decodedPhase (transportState compact Index U s) =
      decodedPhase (transportState compact Index U t) ↔ decodedPhase s = decodedPhase t := by
  have hdet : U.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hU
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h
    exact zero_ne_one h
  rw [decodedPhase_transport U hU hs, decodedPhase_transport U hU ht]
  constructor
  · exact mul_left_cancel₀ hdet
  · exact congrArg (fun z : ℂ => U.det * z)

/-- The calculated finite evaluation preserves and reflects equality of
phase readouts under the same full transport. Whole inputs may differ. -/
-- Review role: MAIN | ProducedPhaseFiberTransport.finite_fiber_transport_iff
theorem finite_fiber_transport_iff (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (p : GeneratedSectionPresentations.Presentation (enrich s))
    (q : GeneratedSectionPresentations.Presentation (enrich t))
    (pU : GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U s)))
    (qU : GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U t))) :
    finitePhase (transportState compact Index U s) pU =
      finitePhase (transportState compact Index U t) qU ↔ finitePhase s p = finitePhase t q := by
  simp only [finitePhase_eq_decoded]
  exact decodedPhase_fiber_transport_iff U hU hs ht

/-- Actual recursive production preserves these readout fibers even at
different event depths, before and after the same full input transport. -/
-- Review role: BRIDGE | ProducedPhaseFiberTransport.decodedPhase_fiber_transported_iterates_iff
theorem decodedPhase_fiber_transported_iterates_iff
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t) (m k : ℕ) :
    decodedPhase (((gluedProposal compact Index).successor^[m])
      (transportState compact Index U s)) =
    decodedPhase (((gluedProposal compact Index).successor^[k])
      (transportState compact Index U t)) ↔ decodedPhase s = decodedPhase t := by
  rw [decodedPhase_iterate (transportState_admitted compact Index U hU hs),
    decodedPhase_iterate (transportState_admitted compact Index U hU ht)]
  exact decodedPhase_fiber_transport_iff U hU hs ht

section Realized

variable [TopologicalSpace (Kernel × State compact (Option Index))]
variable [T2Space (Kernel × State compact (Option Index))]
variable (P : DRK.ClosureProposal Kernel (State compact (Option Index)))
variable (hreal : DRK.Analytic.Realizes
  (GeneratedSectionPresentations.presentations compact (Option Index)) atTop P)

include hreal

/-- Realizing the same generated presentation family identifies the fibers
of the decoded successor readout with those of the actual constructor. -/
-- Review role: BRIDGE | ProducedPhaseFiberTransport.realized_fiber_iff_decoded
theorem realized_fiber_iff_decoded {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t) :
    phaseFromProduced s.direction (1 / 2 : ℂ)
      ((P.successor (enrich s)).content none : Section) =
    phaseFromProduced t.direction (1 / 2 : ℂ)
      ((P.successor (enrich t)).content none : Section) ↔ decodedPhase s = decodedPhase t := by
  rw [realized_decoded_phase P hreal hs, realized_decoded_phase P hreal ht]

/-- The calculated character transports actual successor-limit fibers for
any proposal realizing these same presentations. No finite-stage fiber law
or whole-output covariance is postulated. -/
-- Review role: MAIN | ProducedPhaseFiberTransport.realized_fiber_transport_iff
theorem realized_fiber_transport_iff (U : ActualPhaseCharacter.TransportGroup)
    {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t) :
    phaseFromProduced (transportState compact Index U s).direction (1 / 2 : ℂ)
      ((P.successor (enrich (transportState compact Index U s))).content none : Section) =
    phaseFromProduced (transportState compact Index U t).direction (1 / 2 : ℂ)
      ((P.successor (enrich (transportState compact Index U t))).content none : Section) ↔
    phaseFromProduced s.direction (1 / 2 : ℂ)
      ((P.successor (enrich s)).content none : Section) =
    phaseFromProduced t.direction (1 / 2 : ℂ)
      ((P.successor (enrich t)).content none : Section) := by
  rw [realized_fiber_iff_decoded P hreal
    (transportState_admitted compact Index U U.property.1 hs)
    (transportState_admitted compact Index U U.property.1 ht),
    realized_fiber_iff_decoded P hreal hs ht]
  exact decodedPhase_fiber_transport_iff U U.property.1 hs ht

end Realized
end Drk.FPL.ProducedPhaseFiberTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
