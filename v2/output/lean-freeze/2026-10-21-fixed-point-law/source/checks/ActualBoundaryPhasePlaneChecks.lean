import Drk.Papers.NoFreeParameters.ActualBoundaryPhasePlane

open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualPhaseResponseLine ActualGeneratorSector
open ActualBoundaryPhasePlane

-- Boundary normality, not a chosen matrix representation, reconstructs the plane.
example {q v : Vec} (hq : ∑ i, Complex.normSq (q i) = 1) :
    v ∈ phasePlane q ↔ ∀ w, Horizontal q w → realPairing v w = 0 :=
  mem_phasePlane_iff_normal hq

-- Changing the carried determinant phase does not enlarge the actual plane.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    actualPlane (phaseCurve compact Index s t) = actualPlane s :=
  actualPlane_phaseCurve hs t

-- This holds for any two admitted configurations with the same entering
-- anchor; agreement of their phase registers or extra content is unnecessary.
example {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (hu : s.direction = t.direction) : actualPlane s = actualPlane t :=
  actualPlane_descends_input_anchor hs ht hu

-- The invariance theorem accepts an arbitrary real metric equivalence;
-- there is deliberately no complex-linearity assumption.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hh : ∀ x, Horizontal (producedAnchor s) x ↔ Horizontal (producedAnchor s) (U x))
    {v : Vec} : v ∈ actualPlane s ↔ U v ∈ actualPlane s :=
  actualPlane_preserved_boundary hs U hmetric hh

-- Actual input isotropy preserves the same plane without requiring the
-- whole transported state (phase and every section included) to be fixed.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (hu : U.mulVec s.direction = s.direction)
    {v : Vec} (hv : v ∈ actualPlane s) : U.mulVec v ∈ actualPlane s :=
  actualPlane_invariant_of_input_anchor_fixed U hU hs hu hv

#print axioms mem_phasePlane_iff_complex_multiple
#print axioms phasePlane_smul_eq
#print axioms mem_phasePlane_iff_normal
#print axioms phasePlane_eq_of_horizontal_eq
#print axioms phasePlane_transport
#print axioms actualPlane_eq_phasePlane
#print axioms actualPlane_eq_input_companion_plane
#print axioms actualPlane_descends_input_anchor
#print axioms actualPlane_phaseCurve
#print axioms actualPlane_transport_mem
#print axioms actualPlane_invariant_of_input_anchor_fixed
#print axioms actualPlane_descends_horizontal
#print axioms actualPlane_preserved_boundary
