import ThermalExcessReturn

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

/-- Read a positive product and both finite counts on the first
    observation. At a later actual observation twice the new gap
    is smaller than the first. Both readings use the same unit. -/
theorem thermal_excess_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s k c g H B T S E x Z q t a b y u i L₁ L₂ X₁ X₂ D J
        j T' S' E' Y v : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      am_mul Q e o r r c ∧ am_mul Q e o s r g ∧ am_mul Q e o g g H ∧ am_mul Q e o r B e ∧
      WeightedEnergy Q e o K L r s k e T S E ∧ IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧
      IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q a i q ∧ IntrinsicSum Q b u t ∧
      IntrinsicSum Q y u e ∧ ro_positive Q e o u ∧
      IntrinsicSum Q q L₁ e ∧ IntrinsicSum Q a L₂ e ∧ IntrinsicSum Q t X₁ e ∧ IntrinsicSum Q b X₂ e ∧
      WindowBox Q e o y u L₁ L₂ X₁ X₂ D ∧ WindowBox Q e o y u i i u u J ∧
      ro_positive Q e o Z ∧ am_mul Q e o D Z J ∧
      (∀ W, (∃ f' h' a' b', am_mul Q e o r W f' ∧ am_mul Q e o D f' h' ∧
        am_mul Q e o H J a' ∧ am_mul Q e o s a' b' ∧ IntrinsicSum Q D b' h') ↔ SameRow Q W E) ∧
      rc_count Q e o j ∧ ro_less Q e o e j ∧ WeightedEnergy Q e o K L r s k j T' S' E' ∧
      IntrinsicSum Q B Y E' ∧ ro_positive Q e o Y ∧ am_mul Q e o r Y v ∧ ro_less Q e o v x := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_excess_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,k,c,g,_,H,B,two,three,five,four,six,_,gg,half,ce,ne,_,cr,nr,self,make,read,_⟩ := part
  obtain ⟨T,S,E,first⟩ := make e ce ne
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,x,_,_,_,_,_,_,_,_,_,Z,
    _,_,_,_,_,_,_,_,_,_,_,bx,px,_,_,_,_,_,_,_,_,_,_,pz,_,_,_,_,_,_,_,shrink,
    q,t,a,b,y,u,i,tt,ss,ai,bu,_,yu,pu,base,top,grid⟩ := read e T S E ne first
  obtain ⟨L₁,L₂,X₁,X₂,D,J,ql,al,tx,bx',den,gap,_,_,_,_,dj,only⟩ := grid y u yu pu base top
  obtain ⟨j,cj,ej,later⟩ := shrink r cr nr
  obtain ⟨⟨T',S',E',next⟩,all⟩ := later j cj (self j)
  obtain ⟨Y,v,by',py,ry,vx⟩ := all T' S' E' next
  exact ⟨X,Q,e,o,K,L,r,s,k,c,g,H,B,T,S,E,x,Z,q,t,a,b,y,u,i,L₁,L₂,X₁,X₂,D,J,j,T',S',E',Y,v,
    ee,origin,solution,two,three,five,four,six,gg,half,first,bx,px,tt,ss,ai,bu,yu,pu,
    ql,al,tx,bx',den,gap,pz,dj,only D J den gap,cj,ej,next,by',py,ry,vx⟩

#print axioms thermal_excess_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
