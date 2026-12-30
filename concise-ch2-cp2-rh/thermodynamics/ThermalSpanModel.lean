import ThermalSpanReturn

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

/-- In the same constructed relation the unit shell gives an exact
    partition, while the half shell admits no partition at all.
    The two fitted ratios agree at the positive example. -/
theorem thermal_span_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s g q t p T S z : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q g g e ∧
    ro_positive Q e o g ∧ ro_less Q e o g e ∧
    SpanReach Q e o q e ∧ UnitPartition Q e o q (SpanGrid Q e o q) ∧
    (∀ R, UnitPartition Q e o q R → ∀ u, SpanGrid Q e o q u ↔ ∃ v, R v ∧ SameRow Q v u) ∧
    am_mul Q e o e p e ∧ PeakRatio Q e o K L r s e T ∧ PeakRatio Q e o K L r s p S ∧
    IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q q t e ∧ SameRow Q S T ∧
    (∃ x h v d c j, ap_value Q e o x x g ∧ ShellRow Q e o K L x h v d c j ∧
      am_mul Q e o v g z ∧ IntrinsicSum Q z v e) ∧
    (¬ SpanReach Q e o z e) ∧ (¬ ∃ R, UnitPartition Q e o z R) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_span_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,g,two,three,_,ce,pe,half,pg,ge,ng,cr,bound,_,all⟩ := part
  obtain ⟨_,_,q,t,_,_,_,_,_,_,qt,_,_,_,_,_,reach,_,pack⟩ := all e pe.1
  obtain ⟨partition,unique,_,_,_,fit⟩ := pack ce
  obtain ⟨p,T,S,ep,top,cold,_,_,tt,ss,_,_,tie,_⟩ := fit pe.2
  obtain ⟨x,h,z,v,d,c,j,xx,row,eh,zv,_,_,vg,_,_,path,exactCover,_⟩ := all g pg.1
  exact ⟨X,Q,e,o,K,L,r,s,g,q,t,p,T,S,z,ee,origin,solution,two,three,half,pg,ge,
    reach.mpr ce,partition,unique,ep,top,cold,tt,ss,qt,tie.mpr am_refl,
    ⟨x,h,v,d,c,j,xx,row,vg,zv⟩,fun yes => ng (path.mp yes),
    fun cov => ng ((exactCover r cr (bound h eh)).mp cov)⟩

#print axioms thermal_span_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
