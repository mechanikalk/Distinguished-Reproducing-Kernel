import ThermalTangentReturn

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

/-- At the measured count ratio 1/3 a finite total, a unique
    tangent and actual chords from both directions occur together. -/
theorem thermal_tangent_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s c g G₁ G₂ T Z x W p q A G N S y z i j B H R
        D m n a b C F E J l u I h t : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ am_mul Q e o r r c ∧
      am_mul Q e o s r g ∧ am_mul Q e o s T e ∧
      ShellTotal Q e o K L s e G₁ G₂ Z ∧ ro_positive Q e o Z ∧ am_mul Q e o g Z G ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧
      ModeGeometry Q e o K L r s S y z i j B H R ∧
      ModeGeometry Q e o K L r s D m n a b C F E ∧
      ro_positive Q e o S ∧ ro_less Q e o S T ∧ ro_less Q e o T D ∧
      EntropyTangent Q e o K L r s c p q A G T ∧
      (∀ v, EntropyTangent Q e o K L r s c p q A G v ↔ SameRow Q v T) ∧
      RawChord Q e o r c q A G j B H J l u ∧ am_mul Q e o T l J ∧ am_mul Q e o S u J ∧
      RawChord Q e o r c b C F q A G I h t ∧ am_mul Q e o D h I ∧ am_mul Q e o T t I := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_tangent_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,c,g,_,G₁,G₂,two,three,four,six,_,_,_,ce,ne,cs,rs,no,sample,_,all⟩ := part
  obtain ⟨T,Z,x,W,p,q,A,G,N,st,pt,tot,pz,_,geo,gz⟩ := sample s e r cs ce ne two rs
  obtain ⟨ot,te,tan,only,below,above,fromLow⟩ := all T x W p q A G N geo pt
  obtain ⟨S,y,z,i,j,B,H,R,left,ps,_,lt⟩ := below o no ot
  obtain ⟨D,m,n,a,b,C,F,E,right,pd,td,_⟩ := above e te
  obtain ⟨_,_,_,_,_,_,J,l,u,_,_,_,_,_,_,_,_,_,_,one,_,_,tl,su,_⟩ :=
    fromLow S y z i j B H R left ps lt
  obtain ⟨_,_,_,_,_,_,toHigh⟩ := all D m n a b C F E right pd
  obtain ⟨_,_,_,_,_,_,I,h,t,_,_,_,_,_,_,_,_,_,_,next,_,_,dh,tt,_⟩ :=
    toHigh T x W p q A G N geo pt td
  exact ⟨X,Q,e,o,K,L,r,s,c,g,G₁,G₂,T,Z,x,W,p,q,A,G,N,S,y,z,i,j,B,H,R,D,m,n,a,b,C,F,E,
    J,l,u,I,h,t,ee,origin,solution,two,three,four,six,st,tot,pz,gz,geo,left,right,ps,lt,td,tan,only,
    one,tl,su,next,dh,tt⟩

#print axioms thermal_tangent_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
