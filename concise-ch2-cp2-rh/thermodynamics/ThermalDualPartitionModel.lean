import ThermalDualPartition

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

/-- The two orders of the mixed comparison survive the loss of the
    separate contact cover from the first observation to the second. -/
theorem thermal_dual_partition_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (U' V' : X → Prop) (r a b q t T S A B : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧
    RetentionAfter Q e o K L (SameRow Q o) e U' ∧ RetentionAfter Q e o K L (SameRow Q o) r V' ∧
    IntrinsicSum Q A A a ∧ IntrinsicSum Q B B b ∧ SameRow Q A B ∧
    UnitPartition Q e o a (SpanGrid Q e o a) ∧ (∃ R, UnitPartition Q e o b R) ∧
    IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧ (¬ SameRow Q S T) ∧
    UnitPartition Q e o q (SpanGrid Q e o q) ∧ (¬ ∃ R, UnitPartition Q e o t R) ∧
    ProjectionSpan Q e o q o t ∧ ProjectionSpan Q e o t t e ∧
    ProjectionSpan Q e o t o q ∧ ProjectionSpan Q e o q q e ∧ ¬ SameRow Q q t := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_dual_partition (polar_recover sol ee)).2 e ee
  obtain ⟨_,r,_,_,two,_,_,ce,ne,cr,nr,re,make,read⟩ := part
  obtain ⟨U',first⟩ := make e ce
  obtain ⟨V',second⟩ := make r cr
  obtain ⟨_,_,_,_,a,b,A,B,_,_,_,_,_,_,_,aa,bb,_,_,_,_,_,_,_,left,_,_,right,_,tie,_⟩ :=
    read e U' ne first
  obtain ⟨_,_,_,_,q,t,T,S,_,_,_,_,_,_,_,tt,ss,_,_,_,_,_,_,_,outer,⟨u,v⟩,⟨x,y⟩,inner,cuts,temps,_⟩ :=
    read r V' nr second
  exact ⟨X,Q,e,o,K,L,U',V',r,a,b,q,t,T,S,A,B,ee,origin,solution,two,first,second,
    aa,bb,am_rev (tie.mpr am_refl),left,right.mpr am_refl,tt,ss,
    fun eq => re (temps.mp eq),outer,fun cov => re (inner.mp cov),
    u,v,x,y,fun eq => re (cuts.mp eq)⟩

#print axioms thermal_dual_partition_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
