import ThermalResolutionReturn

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

/-- The half shell fails the original reach test and gives the
    same pair on two different completed partitions. -/
theorem thermal_resolution_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s a b x h q t p E C J H G N : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ am_mul Q e o r a e ∧ am_mul Q e o s b a ∧
      ap_value Q e o x x a ∧ ShellRow Q e o K L x h p E C J ∧
      IntrinsicSum Q e a h ∧ IntrinsicSum Q q t e ∧ am_mul Q e o h t e ∧
      (¬ SpanReach Q e o q e) ∧ IntrinsicSum Q s s H ∧ ro_less Q e o s H ∧
      PartitionRefinement Q e o q s ∧ PartitionRefinement Q e o q H ∧
      RefinedReading Q e o K L h s a b G N ∧ RefinedReading Q e o K L h H a b G N := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_resolution_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,_,_,a,b,two,three,_,_,_,ra,sb,_,sample,_⟩ := part
  obtain ⟨x,h,q,t,p,E,C,J,H,G,N,rest⟩ := sample
  exact ⟨X,Q,e,o,K,L,r,s,a,b,x,h,q,t,p,E,C,J,H,G,N,ee,origin,solution,two,three,ra,sb,rest⟩

#print axioms thermal_resolution_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
