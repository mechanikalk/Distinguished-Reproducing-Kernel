import AbcDirectRestricted
import AbcDirectTall

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {N H : X}

/-- Even after the cutoff and the comparison multiplier have been
    fixed, the simultaneous high conditions occur. -/
theorem abc_direct_witness_high (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hH : rc_count Q e o H) (dH : Within Q e o d H)
    (hN : rc_count Q e o N) :
    ∃ a b c n r q U V B W, AbcDirectCase Q e o d H N a b c n r e q U V B W := by
  obtain ⟨j,q,m,s,A,point,pair,Ns,high⟩ := abc_direct_tall w two hH dH hN
  obtain ⟨a,b,c,n,r,U,V,B,W,entry,_⟩ := abc_direct_case w two dH point pair hN Ns high
  exact ⟨a,b,c,n,r,q,U,V,B,W,entry⟩

#print axioms abc_direct_witness_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
