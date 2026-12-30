import RHZetaReadings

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

/-- The local return input suffices for all finite sections. -/
theorem zeta_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
      let result := ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧
        AxisReadings Q e K ∧ (∀ Z, Z ↔ hs_member K L Z) ∧
        ∀ F : X → X → X → Prop, F = K ∨ F = L →
          let R := ContactLevel (Links F)
          Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
            AxisReadings R e K ∧ hs_member K L (AxisReadings R e K)
      result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  refine ⟨_,_,sol,?_⟩
  intro result
  have out : result := ⟨polar_recover sol ee,zeta_solution sol,hs_member_rule sol,zeta_face sol ee⟩
  exact ⟨out,(hs_member_rule sol _).mp out⟩

open Concise.ClaudeModel (po pf)
open Concise.FieldModel.Euclid (Complex)

/-- A closed realization with the proof and the record of the axis readings. -/
theorem zeta_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Q e e ∧ rax_solution Q e K L ∧ AxisReadings Q e K ∧ hs_member K L (AxisReadings Q e K) := by
  obtain ⟨R,N,base⟩ := hs_model_base Complex
  obtain ⟨_,_,original⟩ := hs_frame_support.mp ⟨po,pf,R,N,base,hs_constructed_closure⟩
  obtain ⟨ee,sol⟩ := axisread_level original
  obtain ⟨K,L,pair,_,saved⟩ := (zeta_return (polar_recover sol ee)).2 _ ee
  have axis := (hs_member_read saved).2.1
  exact ⟨_,_,_,K,L,ee,pair,axis,(hs_member_rule pair _).mp axis⟩

#print axioms zeta_return
#print axioms zeta_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
