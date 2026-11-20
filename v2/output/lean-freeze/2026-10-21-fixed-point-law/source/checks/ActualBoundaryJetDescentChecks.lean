import Drk.Papers.NoFreeParameters.ActualBoundaryJetDescent

open Drk.FPL.ActualBoundaryJetDescent Drk.FPL.GlobalReturnSuccessor
open Drk.FPL.ProducedBoundaryResponse Drk.FPL.IntrinsicPhaseSuccessor

example {compact : Bool} {q : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) (v : Vec) :
    markerJet compact q v = 0 ↔ Horizontal q v := markerJet_zero_iff_horizontal hq v

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    actualJet s v = 0 ↔ Horizontal (producedAnchor s) v := actualJet_zero_iff_horizontal hs v

example {compact : Bool} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (q v : Vec) :
    markerJet compact (U.mulVec q) (U.mulVec v) = markerJet compact q v :=
  markerJet_unitary U hU q v

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (z : ℂ) :
    ∃! v : Drk.FPL.ActualBoundaryPhasePlane.actualPlane s, actualJet s v = z :=
  actualJet_bijective_on_plane hs z

#print axioms markerJet_formula
#print axioms markerJet_zero_iff_horizontal
#print axioms actualJet_eq
#print axioms actualJet_zero_iff_horizontal
#print axioms markerJet_on_complex_line
#print axioms actualJet_response
#print axioms markerJet_transport
#print axioms horizontal_transport_of_kernel
#print axioms markerJet_unitary
#print axioms actualJet_transport
#print axioms actualPlane_from_jet_nullspace
#print axioms actualPlane_descends_jet_nullspace
#print axioms actualPlane_preserved_of_kernel_boundary
#print axioms actualJet_bijective_on_plane
#print axioms determinant_readout_on_plane
#print axioms actualJet_matches_determinant_readout
#print axioms recursive_plane_reconstruction
