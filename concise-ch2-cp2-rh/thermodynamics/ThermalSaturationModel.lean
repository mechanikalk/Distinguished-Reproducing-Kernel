import ThermalSaturationReturn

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

/-- On one solution both closures exist, the first evaluation has
    a single blank, and the same shell has a split on the closure.
    A required contact pattern extends beyond all emitted labels. -/
theorem thermal_saturation_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
        (V' : X → Prop) (t j f : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      let H := ReachedRows Q e o K L
      let E := TableLabels K L
      H o ∧ (∀ z, RetainedRows Q e o K L H z ↔ H z) ∧
      (∀ z, H z → E z) ∧ (∀ z, RetainedRows Q e o K L E z ↔ E z) ∧
      (∀ z, Contact.Next K L E z ↔ E z) ∧ Q j e ∧ Q j f ∧ ¬ Q e f ∧ ¬ E j ∧
      RetentionAfter Q e o K L (SameRow Q o) e V' ∧
      SingleBlank Q e o L V' t ∧ SplitBlank Q e o L H t ∧
      ¬ ColdVanishes Q e o K o ∧ ColdVanishes Q e o K e ∧
      ∃ q v, hs_read Q e o true e e e o q v ∧ SplitBlank Q e o L H q := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_saturation_return (polar_recover sol ee)).2 e ee
  obtain ⟨start,fixed,_,inside,_,labels,opposite,_,⟨j,f,je,jf,ef,out⟩,_,runs,_,_,_,_,stages,
    _,_,_,_,ce,ne,live,gone,witness⟩ := part
  obtain ⟨V',run⟩ := runs e ce (SameRow Q o)
  obtain ⟨t,one,many⟩ := stages e V' ne run
  exact ⟨X,Q,e,o,K,L,V',t,j,f,ee,origin,solution,start o am_refl,fixed,inside,labels,
    opposite,je,jf,ef,out,run,one,many,live,gone,witness⟩

#print axioms thermal_saturation_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
