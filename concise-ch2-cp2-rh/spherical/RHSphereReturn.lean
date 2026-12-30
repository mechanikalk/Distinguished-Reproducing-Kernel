import RHSphereSolution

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
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Use exactly the local selection input. Either presentation recovers
    the same comparison, and the recovered solution supplies the results. -/
theorem sphere_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
    let result := HermitianReadings Q e K L ∧ SphereReadings Q e K L ∧
      ∀ F : X → X → X → Prop, F = K ∨ F = L →
        let R := ContactLevel (Links F)
        Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
        SphereReadings R e K L ∧ hs_member K L (SphereReadings R e K L)
    result ∧ hs_member K L result := by
  obtain ⟨mark,all⟩ := joined_return given
  refine ⟨mark,?_⟩
  intro e ee
  obtain ⟨K,L,sol,⟨_,herm,again⟩,_⟩ := all e ee
  refine ⟨_,_,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨herm,sphere_solution sol,?_⟩
  intro F side R
  obtain ⟨eq,loop,pair,_⟩ := again F side
  have out := sphere_solution pair
  exact ⟨eq,loop,pair,out,(hs_member_rule pair _).mp out⟩

/-- A closed realization with the recording rule and its applications
    on the very solution on which the labels and action are read. -/
theorem sphere_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Q e e ∧ rax_solution Q e K L ∧ HermitianReadings Q e K L ∧ SphereReadings Q e K L ∧
      hs_member K L (SphereReadings Q e K L) ∧
      hs_member K L (∀ Z : Prop, Z ↔ ∀ (Y : Type) (R : Y → Y → Prop) (i : Y) (A B : Y → Y → Y → Prop),
        rax_solution R i A B → hs_member A B Z) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := joined_model
  obtain ⟨K,L,pair,_,record⟩ := (sphere_return (polar_recover sol ee)).2 e ee
  obtain ⟨herm,out,_⟩ := hs_member_read record
  exact ⟨X,Q,e,K,L,ee,pair,herm,out,(hs_member_rule pair _).mp out,joined_rules pair⟩

#print axioms sphere_return
#print axioms sphere_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
