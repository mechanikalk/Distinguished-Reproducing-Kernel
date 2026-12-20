import ThermalContactCooling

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

/-- The first two observations in a closed solution. The outer ratio
    rises by exactly the fall of the contact ratio. The blank returns
    at both stages, including the earlier, warmer observation. -/
theorem thermal_contact_cooling_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s : X) (V' W' : X → Prop) (d m u t y l z v C₁ C₂ S T h : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ K o o e ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    RetentionAfter Q e o K L (SameRow Q o) e V' ∧ RetentionAfter Q e o K L V' e W' ∧
    RadiusPeak Q e o V' d m ∧ RadiusPeak Q e o W' y l ∧ ro_less Q e o m l ∧
    NearestContact Q e o V' u t ∧ Q d u ∧ L d u o ∧
    NearestContact Q e o W' z v ∧ Q y z ∧ L y z o ∧
    (∀ b, V' b → ¬ Q b z) ∧ ro_less Q e o v t ∧
    PeakRatio Q e o K L r s m C₁ ∧ PeakRatio Q e o K L r s l C₂ ∧
    PeakRatio Q e o K L r s t T ∧ PeakRatio Q e o K L r s v S ∧
    ro_positive Q e o S ∧ ro_positive Q e o h ∧
    IntrinsicSum Q C₁ h C₂ ∧ IntrinsicSum Q S h T ∧
    ∃ y' z' i j B H R x W p q A G N a b c f U V g,
      ModeGeometry Q e o K L r s S y' z' i j B H R ∧ SameRow Q i v ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ SameRow Q p t ∧
      EntropyBand Q e o B R a b ∧ EntropyBand Q e o A N c f ∧ ro_less Q e o b c ∧
      am_mul Q e o S B V ∧ am_mul Q e o T A U ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_contact_cooling (polar_recover sol ee)).2 e ee
  obtain ⟨_,r,s,_,two,three,_,ce,ne,cell,_,_,_,_,counts⟩ := part
  obtain ⟨⟨V',run⟩,all⟩ := counts e ce ne
  obtain ⟨_,d,m,u,t,_,_,_,_,top,_,_,_,_,_,_,_,_,du,blank,least,_,_,later⟩ := all V' run
  obtain ⟨_,W',y,l,z,v,_,next,_,_,high,ml,near,yz,back,_,new',laws⟩ := later e ce ne
  obtain ⟨C₁,C₂,S,T,y',z',i,j,B,H,R,x,W,p,q,A,G,N,cold,hot,early,last,vt,_,ps,_,
    low,iv,up,pt,_,⟨a,b,c,f,ab,cf,bc⟩,h,_,U,V,g,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sh,delta,
    ph,_,ta,sb,vg,pg,_⟩ := laws
  exact ⟨X,Q,e,o,K,L,r,s,V',W',d,m,u,t,y,l,z,v,C₁,C₂,S,T,h,ee,origin,pair,cell.1,
    two,three,run,next,top,high,ml,least,du,blank,near,yz,back,new',vt,cold,hot,
    early,last,ps,ph,delta,sh,y',z',i,j,B,H,R,x,W,p,q,A,G,N,a,b,c,f,U,V,g,
    low,iv,up,pt,ab,cf,bc,sb,ta,vg,pg⟩

#print axioms thermal_contact_cooling_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
