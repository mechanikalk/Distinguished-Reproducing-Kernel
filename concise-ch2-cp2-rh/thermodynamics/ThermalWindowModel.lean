import ThermalWindowReturn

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

/-- One actual observation, measured at the least resolution and
    with its step halved. The three counts strictly increase while
    the two products read from those counts stay fixed. -/
theorem thermal_window_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (U' : X → Prop) (r x m z' p q t a b A N L' R' u d y R n A₁ B₁ A₂ B₂ Z C₁ C₂ G₁ G₂ D W J
        v z L₁ L₂ X₁ X₂ D' W' J' : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧
      RetentionAfter Q e o K L (SameRow Q o) e U' ∧
      RadiusPeak Q e o U' x m ∧ NearestContact Q e o U' z' p ∧ Q x z' ∧
      IntrinsicSum Q a d q ∧ IntrinsicSum Q b u t ∧ am_mul Q e o u m d ∧
      EntropyBand Q e o A N L' R' ∧
      (∀ x, (∀ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o A₁ B₁) (TotalReport Q e o A₂ B₂) v → RadialLe Q e o v x) ↔
        RadialLe Q e o Z x) ∧
      UnitPartition Q e o y (SpanGrid Q e o y) ∧ UnitPartition Q e o v (SpanGrid Q e o v) ∧
      IntrinsicSum Q y u e ∧ IntrinsicSum Q v z e ∧ am_mul Q e o z r u ∧ ro_less Q e o z u ∧
      IntrinsicSum Q q C₁ e ∧ IntrinsicSum Q a C₂ e ∧ IntrinsicSum Q t G₁ e ∧ IntrinsicSum Q b G₂ e ∧
      WindowBox Q e o y u C₁ C₂ G₁ G₂ D ∧
      WindowBox Q e o y u e e e e W ∧ WindowBox Q e o y u d d u u J ∧
      IntrinsicSum Q q L₁ e ∧ IntrinsicSum Q a L₂ e ∧ IntrinsicSum Q t X₁ e ∧ IntrinsicSum Q b X₂ e ∧
      WindowBox Q e o v z L₁ L₂ X₁ X₂ D' ∧
      WindowBox Q e o v z e e e e W' ∧ WindowBox Q e o v z d d u u J' ∧
      ro_less Q e o D D' ∧ ro_less Q e o W W' ∧ ro_less Q e o J J' ∧
      am_mul Q e o R R W ∧ am_mul Q e o m m J ∧
      am_mul Q e o D N W ∧ am_mul Q e o D Z J ∧ am_mul Q e o D' N W' ∧ am_mul Q e o D' Z J' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_window_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,_,_,two,_,_,ce,ne,cr,nr,er,existsAt,all⟩ := part
  obtain ⟨U',run⟩ := existsAt e ce
  obtain ⟨x,m,z',p,_,_,q,t,a,b,_,_,_,_,_,A,N,_,_,L',R',_,u,d,y,_,R,
    peak,near,hit,_,_,_,_,_,_,_,band,_,_,ad,bu,um,yu,_,_,cover,_,_,_,_,realize,
    n,A₁,B₁,A₂,B₂,Z,C₁,C₂,G₁,G₂,D,W,J,_,_,_,_,sup,qc,ac,tg,bg,den,full,gap,
    _,_,_,_,rr,mm,dn,dz,trials⟩ := all e U' ne run
  obtain ⟨v,z,vz,pz,zr,other,rb,rt,less⟩ := realize r cr nr
  obtain ⟨L₁,L₂,X₁,X₂,D',W',J',_,_,_,ql,al,tx,bx,bb,ww,jj,_,_,_,_,_,_,_,change,bn,bz,_⟩ :=
    trials v z vz pz rb rt
  obtain ⟨lt,dd,up,more⟩ := change.resolve_left (fun eq => (less er).2 eq.1)
  exact ⟨X,Q,e,o,K,L,U',r,x,m,z',p,q,t,a,b,A,N,L',R',u,d,y,R,n,A₁,B₁,A₂,B₂,Z,C₁,C₂,G₁,G₂,
    D,W,J,v,z,L₁,L₂,X₁,X₂,D',W',J',ee,origin,solution,two,run,peak,near,hit,ad,bu,um,band,
    sup,cover,other,yu,vz,zr,lt,qc,ac,tg,bg,den,full,gap,ql,al,tx,bx,bb,ww,jj,dd,up,more,
    rr,mm,dn,dz,bn,bz⟩

#print axioms thermal_window_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
