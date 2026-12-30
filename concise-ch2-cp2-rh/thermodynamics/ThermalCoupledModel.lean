import ThermalCoupledReturn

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

/-- The first two retained collections already give strict separation
    on the direct intervals. Both energy changes have one positive
    witness, while the two ratios move in opposite directions. -/
theorem thermal_coupled_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s : X) (E' H' : X → Prop) (x m z p y n z' v : X)
      (T S F G a b A N U V l j T' S' F' G' a' b' A' N' U' V' l' j' h g : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    RetentionAfter Q e o K L (SameRow Q o) e E' ∧ RetentionAfter Q e o K L E' e H' ∧
    RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧ Q x z ∧
    RadiusPeak Q e o H' y n ∧ NearestContact Q e o H' z' v ∧ Q y z' ∧
    am_mul Q e o m p e ∧ am_mul Q e o n v e ∧ ro_less Q e o m n ∧ ro_less Q e o v p ∧
    CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
    CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V' ∧
    EntropyBand Q e o A N l j ∧ EntropyBand Q e o A' N' l' j' ∧ ro_less Q e o j l' ∧
    ro_less Q e o A A' ∧ ro_less Q e o N N' ∧
    ro_positive Q e o h ∧ IntrinsicSum Q T h T' ∧ IntrinsicSum Q S' h S ∧
    ro_positive Q e o g ∧ IntrinsicSum Q U g U' ∧ IntrinsicSum Q V g V' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_coupled_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,_,_,two,three,_,_,_,ce,ne,_,_,counts⟩ := part
  obtain ⟨E',x,m,z,p,run,top,near,xz,_,_,mp,
    T,S,_,_,F,G,a,b,A,N,U,V,_,l,j,_,_,_,_,_,_,_,pair,_,_,_,_,band,later⟩ := counts e ce ne
  obtain ⟨_,H',y,n,z',v,_,next,_,_,high,least,yz,_,nv,mn,vp,
    T',S',_,_,F',G',a',b',A',N',U',V',_,l',j',_,_,_,_,_,_,_,pair',_,_,_,_,band',
    _,_,apart,_,_,_,_,_,rise,nn,⟨h,ph,th,sh⟩,_,_,g,pg,ug,vg⟩ := later e ce ne
  exact ⟨X,Q,e,o,K,L,r,s,E',H',x,m,z,p,y,n,z',v,T,S,F,G,a,b,A,N,U,V,l,j,
    T',S',F',G',a',b',A',N',U',V',l',j',h,g,ee,origin,solution,two,three,run,next,
    top,near,xz,high,least,yz,mp,nv,mn,vp,pair,pair',band,band',apart,rise,nn,
    ph,th,sh,pg,ug,vg⟩

#print axioms thermal_coupled_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
