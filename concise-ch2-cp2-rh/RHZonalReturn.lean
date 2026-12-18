import RHZonalOrbit
import RHZonalSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- Reopen the stored object. The comparison uses the same unit, origin,
    signs and coefficients on the same carrier. -/
theorem zonal_comparison (saved : hs_member K (hs_dual K) (ZonalObject Q e o f K)) :
    hs_member K (hs_dual K) (ZonalObject Q e o f K ∧ ZonalSplit Q e o K (hs_dual K)) := by
  have obj := hs_member_read saved
  obtain ⟨sol,pin⟩ := hs_shared_recover obj.1
  obtain ⟨p,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have eq := pin (rw_exact pin (am_null w)) ((am_is_zero w).mp obj.2.1)
  subst p
  exact (hs_member_rule sol _).mp ⟨obj,zonal_split w pin k' l'⟩

theorem zonal_return_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K, hs_member K (hs_dual K)
      (ZonalObject Q e o f K ∧ ZonalSplit Q e o K (hs_dual K)) := by
  obtain ⟨e,o,f,K,saved⟩ := zonal_iff.mp h
  exact ⟨e,o,f,K,zonal_comparison saved⟩

theorem zonal_return_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
      ∃ e o f K, hs_member K (hs_dual K)
        (ZonalObject Q e o f K ∧ ZonalSplit Q e o K (hs_dual K)) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,zonal_return_from_datum h⟩

#print axioms zonal_comparison
#print axioms zonal_return_from_datum
#print axioms zonal_return_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
