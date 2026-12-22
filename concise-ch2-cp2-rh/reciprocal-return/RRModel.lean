import RRReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- The existing field realization is used solely to instantiate the
    datum. The complete package is then read from the general theorem. -/
theorem rr_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Q e e ∧ rax_solution Q e K L ∧ RRResults Q e K L ∧ hs_member K L (RRResults Q e K L) := by
  obtain ⟨_,_,_,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨K,L,pair,_,saved⟩ := (rr_return (polar_recover sol ee)).2 _ ee
  have out := (hs_member_read saved).1
  exact ⟨_,_,_,K,L,ee,pair,out,(hs_member_rule pair _).mp out⟩

#print axioms rr_model

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
