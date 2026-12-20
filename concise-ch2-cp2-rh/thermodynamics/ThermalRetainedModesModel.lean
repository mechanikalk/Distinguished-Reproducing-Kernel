import ThermalRetainedModes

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

/-- Two successive peak ratios in the constructed model, with
    retained rows, strict inclusion, separated entropy intervals
    and a strictly positive energy change on those same modes. -/
theorem thermal_retained_modes_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s : X) (V' W' : X → Prop) (x y m l S T : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    RetentionAfter Q e o K L (SameRow Q o) e V' ∧ RetentionAfter Q e o K L V' e W' ∧
    RadiusPeak Q e o V' x m ∧ RadiusPeak Q e o W' y l ∧ ro_less Q e o m l ∧
    PeakRatio Q e o K L r s m S ∧ PeakRatio Q e o K L r s l T ∧ ro_less Q e o S T ∧
    ModesWithin Q e o K L r s l S ∧ (∃ P, ModesWithin Q e o K L r s l P ∧
      ¬ ModesWithin Q e o K L r s m P) ∧
    ∃ y' z i j B H R x' W p q A G N a b c d U V g,
      ModeGeometry Q e o K L r s S y' z i j B H R ∧ SameRow Q i m ∧
      ModeGeometry Q e o K L r s T x' W p q A G N ∧ SameRow Q p l ∧
      EntropyBand Q e o B R a b ∧ EntropyBand Q e o A N c d ∧ ro_less Q e o b c ∧
      am_mul Q e o S B V ∧ am_mul Q e o T A U ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_retained_modes (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,two,three,ce,ne,_,_,_,counts⟩ := part
  obtain ⟨V',x,m,_,_,_,_,_,run,top,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,later⟩ := counts e ce ne
  obtain ⟨_,W',y,l,_,next,_,high,_,ml,keep,⟨_,P,_,outside,_,absent,_⟩,_,laws⟩ := later e ce ne
  obtain ⟨S,T,y',z,i,j,B,H,R,x',W,p,q,A,G,N,cold,hot,_,st,low,im,up,pl,_,
    ⟨a,b,c,d,ab,cd,bc⟩,_,_,U,V,g,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ta,sb,vg,pg,_⟩ := laws
  exact ⟨X,Q,e,o,K,L,r,s,V',W',x,y,m,l,S,T,ee,origin,pair,two,three,run,next,
    top,high,ml,cold,hot,st,keep _ cold.1,
    ⟨P,outside.1,absent⟩,
    y',z,i,j,B,H,R,x',W,p,q,A,G,N,a,b,c,d,U,V,g,low,im,up,pl,ab,cd,bc,sb,ta,vg,pg⟩

#print axioms thermal_retained_modes_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
