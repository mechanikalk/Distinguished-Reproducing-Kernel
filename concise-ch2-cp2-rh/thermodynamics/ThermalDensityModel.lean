import ThermalDensityReturn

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

/-- At the unit itself the two strict witnesses occur together.
    This example needs neither an external field nor a supplied row. -/
theorem thermal_density_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (Y B h t d c j q R z H v k a : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      ShellRow Q e o K L e h t d c j ∧ hs_read Q e o true e e e o q t ∧
      am_mul Q e o d q j ∧ am_mul Q e o h j R ∧ am_mul Q e o c c z ∧ am_mul Q e o z q R ∧
      ShellSecant Q e o K L Y B H h v ∧ ro_less Q e o j v ∧ ro_less Q e o v R ∧
      ShellSecant Q e o K L Y B h k a ∧ ro_less Q e o R a := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_density_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,Y,B,_,_,_,_,_,_,_,_,_,_,_,_,ne,test⟩ := part
  obtain ⟨h,t,d,c,j,q,R,row,read,hj,_,_,dq,_,_,_,⟨z,cc,_,_,zq⟩,_,_,_,⟨k,a,up,ra⟩,reject⟩ := test e
  obtain ⟨H,v,down,jv,vr⟩ := reject ne
  exact ⟨X,Q,e,o,K,L,Y,B,h,t,d,c,j,q,R,z,H,v,k,a,ee,origin,solution,
    row,read,dq,hj,cc,zq,down,jv,vr,up,ra⟩

#print axioms thermal_density_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
