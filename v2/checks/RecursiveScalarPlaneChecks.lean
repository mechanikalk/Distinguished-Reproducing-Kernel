import Drk.Papers.NoFreeParameters.RecursiveScalarPlane

open Drk.FPL.RecursiveScalarPlane Drk.FPL.RecursivePhaseWitness
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (r : ℕ) :
    returnAlgebra (((gluedProposal compact Index).successor^[r]) s) = returnAlgebra s :=
  returnAlgebra_orbit hs r

example (compact : Bool) :
    stateGenerator (phaseSeed compact Complex.I) ∉ returnPlane (phaseSeed compact 1) :=
  i_seed_not_mem_one_plane compact

example (compact : Bool) (r t : ℕ) :
    returnAlgebra (((gluedProposal compact Unit).successor^[r]) (phaseSeed compact Complex.I)) ≠
      returnAlgebra (((gluedProposal compact Unit).successor^[t]) (phaseSeed compact 1)) :=
  history_algebras_different compact r t

#print axioms returnAlgebra_orbit
#print axioms returnPlane_orbit
#print axioms generator_transported_history
#print axioms twoTerm_transport
#print axioms returnPlane_le_algebra
#print axioms seed_generator
#print axioms two_seeds_admitted
#print axioms quarterInput_unitary
#print axioms quarter_transports_seed
#print axioms seed_generators_not_commute
#print axioms i_seed_not_mem_one_algebra
#print axioms i_seed_not_mem_one_plane
#print axioms seed_algebras_different
#print axioms seed_planes_different
#print axioms history_algebras_different
