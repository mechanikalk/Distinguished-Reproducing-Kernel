import ThermalReturnSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A single returning collection realizes every positive gain.
    Two actual readings in it exhibit a strict energy drop with
    the two temperatures moving in opposite directions. -/
theorem thermal_return_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s B : X) (R' : X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ am_mul Q e o r B e ∧
      PairPass Q e o K L R' R' ∧
      (∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B R' a) ∧
      (∀ z p, ¬ NearestContact Q e o R' z p) ∧
      ∃ x m p T S E y n q T' S' E', R' x ∧ DiagonalEnergy Q e o K L r s x m p T S E ∧
        R' y ∧ DiagonalEnergy Q e o K L r s y n q T' S' E' ∧
        ro_less Q e o m n ∧ ro_less Q e o q p ∧ ro_less Q e o T T' ∧
        ro_less Q e o S' S ∧ ro_less Q e o B E' ∧ ro_less Q e o E' E := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_return_selection (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,_,_,_,_,B,two,three,_,_,_,_,_,half,pe,_,_,move,returns,⟨loop,all,_⟩,_⟩ := part
  obtain ⟨x,m,p,T,S,E,_,_,hx,read,_⟩ := all e pe
  obtain ⟨y,n,q,T',S',E',hy,other,strict⟩ := (move _ _ loop).1 x m p T S E hx read
  exact ⟨X,Q,e,o,K,L,r,s,B,_,ee,origin,solution,two,three,half,loop,all,
    ((returns _ loop).2.2 _ loop).2.2.1,x,m,p,T,S,E,y,n,q,T',S',E',hx,read,hy,other,strict⟩

#print axioms thermal_return_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
