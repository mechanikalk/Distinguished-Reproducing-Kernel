import ThermalMergeReturn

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

/-- The closed model realizes loss of an interior boundary,
    both old partitions, their common refinement and the positive
    interval recovered from it. -/
theorem thermal_merge_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (U' : X → Prop) (x m d n h H c C q t v g R l i a b' Y B d₁ j W A F G N : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      RetentionAfter Q e o K L (SameRow Q o) e U' ∧ RadiusPeak Q e o U' x m ∧
      RadiusPeak Q e o (RetainedRows Q e o K L U') d n ∧
      am_mul Q e o h H g ∧ am_mul Q e o c C R ∧ ro_less Q e o h H ∧ ro_less Q e o H g ∧
      UnitPartition Q e o q (SpanGrid Q e o q) ∧ UnitPartition Q e o v (SpanGrid Q e o v) ∧
      ProjectionCensus Q e o m h c ∧ ProjectionCensus Q e o n H C ∧
      SpanReach Q e o q t ∧ ¬ SpanReach Q e o v t ∧
      (∀ z, (SpanReach Q e o q z ∧ SpanReach Q e o v z) ↔ SameRow Q z o ∨ SameRow Q z e) ∧
      UnitPartition Q e o i (SpanGrid Q e o i) ∧ ProjectionCensus Q e o l g R ∧
      (∀ z, SpanReach Q e o q z → SpanReach Q e o i z) ∧
      (∀ z, SpanReach Q e o v z → SpanReach Q e o i z) ∧
      ro_positive Q e o W ∧ ShellWeight Q e o K L Y B h d₁ j H W ∧
      RefinedReading Q e o K L h g a b' A F ∧ RefinedReading Q e o K L H g a b' G N ∧ IntrinsicSum Q A W G := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_merge_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,Y,B,a,b',_,_,_,_,_,_,_,ce,ne,existsAt,all⟩ := part
  obtain ⟨U',x,m,run,peak⟩ := existsAt e ce ne
  obtain ⟨d,n,h,H,c,C,q,t,v,_,g,R,l,_,i,_,_,_,d₁,j,_,_,_,_,_,next,_,_,_,_,_,_,_,hH,cc,_,hlt,Hlt,
    _,_,_,_,_,_,low,high,one,two,seen,lost,meet,_,_,_,_,_,_,cover,prod,left,right,_,_,_,
    ⟨W,pw,weight,_⟩,test⟩ := all e U' x m ne run peak
  obtain ⟨A,F,G,N,first,last,ag⟩ := (test W).mp weight
  exact ⟨X,Q,e,o,K,L,U',x,m,d,n,h,H,c,C,q,t,v,g,R,l,i,a,b',Y,B,d₁,j,W,A,F,G,N,ee,origin,solution,
    run,peak,next,hH,cc,hlt,Hlt,low,high,one,two,seen,lost,meet,cover,prod,left,right,pw,weight,first,last,ag⟩

#print axioms thermal_merge_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
