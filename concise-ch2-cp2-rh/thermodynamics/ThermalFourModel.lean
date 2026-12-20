import ThermalFourReturn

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

/-- In one solution the two contact readings are consecutive
    cuts of an actual partition carrying all four measurements. -/
theorem thermal_four_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (U' : X → Prop) (r s f' x m z p T S q t a b h g u j' y' c d R W I A N L' R' : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s f' ∧
      RetentionAfter Q e o K L (SameRow Q o) e U' ∧
      RadiusPeak Q e o U' x m ∧ NearestContact Q e o U' z p ∧
      PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
      IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q q t e ∧
      IntrinsicSum Q e m h ∧ am_mul Q e o s h g ∧ ro_positive Q e o u ∧
      am_mul Q e o g u e ∧ am_mul Q e o u r b ∧ am_mul Q e o u s t ∧ IntrinsicSum Q b u t ∧
      IntrinsicSum Q e j' g ∧ IntrinsicSum Q y' u e ∧ UnitPartition Q e o y' (SpanGrid Q e o y') ∧
      ProjectionCensus Q e o m h c ∧ ProjectionCensus Q e o j' g R ∧
      am_mul Q e o s s d ∧ am_mul Q e o d c R ∧
      IntrinsicSum Q A I L' ∧ EntropyBand Q e o A N L' R' ∧
      rc_count Q e o W ∧ am_mul Q e o f' h W ∧ am_mul Q e o g I W ∧
      SpanReach Q e o y' q ∧ SpanReach Q e o y' a ∧ SpanReach Q e o y' t ∧ SpanReach Q e o y' b ∧
      ∀ v w, IntrinsicSum Q v w e → ro_positive Q e o w →
        ((SpanReach Q e o v b ∧ SpanReach Q e o v t) ↔
          ∀ i, SpanReach Q e o y' i → SpanReach Q e o v i) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_four_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,f',two,three,five,ce,ne,existsAt,all⟩ := part
  obtain ⟨U',run⟩ := existsAt e ce
  obtain ⟨x,m,z,p,T,S,q,t,a,b,h,_,_,_,_,_,_,_,_,_,A,N,_,_,I,L',R',g,u,_,_,_,j',_,y',c,d,R,W,
    peak,near,_,_,top,cold,tt,ss,qt,_,_,_,_,_,em,_,sh,pu,gu,ur,us,bu,_,_,_,_,_,_,ej,_,yu,_,
    cov,_,grid,full,square,dc,_,_,al,_,band,cw,kh,gf,rq,ra,rt,rb,least⟩ := all e U' ne run
  exact ⟨X,Q,e,o,K,L,U',r,s,f',x,m,z,p,T,S,q,t,a,b,h,g,u,j',y',c,d,R,W,I,A,N,L',R',
    ee,origin,solution,two,three,five,run,peak,near,top,cold,tt,ss,qt,em,sh,pu,gu,ur,us,bu,
    ej,yu,cov,grid,full,square,dc,al,band,cw,kh,gf,rq,ra,rt,rb,fun _ _ vw pw => (least _ _ vw pw).1⟩

#print axioms thermal_four_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
