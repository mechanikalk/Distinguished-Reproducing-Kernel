import ThermalDirectionReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- On every inhabited carrier the full relation passes both
    modified return tests with an ordinary positive entry. Every
    direction contains every point. Thus the proper test in the
    directional presentation cannot simply be deleted. -/
theorem thermal_direction_boundary (u : X) :
    ∃ R : X → X → Prop, (∃ x y, R x y) ∧ DirectionalEntryReturn R ∧
      (∀ e x, R e e → Contact.A R e x → ∃ T, (SameViews R T ∨ ∀ i j, ¬ T i j) ∧
        ∀ S, SameViews R S → ∀ a, Contact.A R e a →
          (S x a ↔ ReadThrough R T (ReadThrough R S T) e a)) ∧
      (∀ i t, Contact.A R i t) ∧ ¬ ∃ b, Origin R b := by
  let R : X → X → Prop := fun _ _ => True
  have all (i t : X) : Contact.A R i t := .inl (fun _ => Iff.rfl)
  refine ⟨R,⟨u,u,True.intro⟩,?_,?_,all,?_⟩
  · intro x k t
    have link : ActiveLink R x k x k := fun _ _ => Iff.rfl
    exact ⟨fun _ => ⟨k,x,k,fun i => all i k,link,link,True.intro⟩,fun _ => True.intro⟩
  · intro e x _ _
    refine ⟨R,.inl ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,?_⟩
    intro S same a _
    obtain ⟨i,row⟩ := views_row (views_reverse same) e
    obtain ⟨_,other⟩ := views_row (views_reverse same) x
    exact ⟨fun _ => ⟨e,fun _ => Iff.rfl,i,row,True.intro⟩,fun _ => (other a).mpr True.intro⟩
  rintro ⟨b,blank⟩
  exact blank b True.intro

#print axioms thermal_direction_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
