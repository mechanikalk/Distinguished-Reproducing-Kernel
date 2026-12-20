import ThermalMeanOrder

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

/-- Compose arbitrary reports and subtract their lower channels.
    The same increment z has the two presentations R*B+V*g and
    S*B+V*i, where i=B+g and R=S+V. No formula for a report enters. -/
theorem thermal_cut_increment (w : rw_marked Q e o f M D P)
    (sv : IntrinsicSum Q S V R) (rv : Aligned Q e V)
    (af : IntrinsicSum Q A F I) (bg : IntrinsicSum Q B g i)
    (ch : IntrinsicSum Q C h J)
    (ri : am_mul Q e o R i j) (sg : am_mul Q e o S g k)
    (ij : IntrinsicSum Q I j J) (fk : IntrinsicSum Q F k h) :
    ∃ z m n p q, IntrinsicSum Q A z C ∧
      am_mul Q e o R B m ∧ am_mul Q e o V g n ∧ IntrinsicSum Q m n z ∧
      am_mul Q e o S B p ∧ am_mul Q e o V i q ∧ IntrinsicSum Q p q z := by
  have grp := (an_group w).reversible
  obtain ⟨z,az⟩ := grp.onto A C
  obtain ⟨a,fc⟩ := grp.toProbeSum.total F C
  have iz := thermal_regroup w (an_swap w af) az fc
  have ak := thermal_regroup w (an_swap w fc) fk ch
  have kz := az_difference w ak ij iz
  obtain ⟨m,rm,_⟩ := am_total w (ad_axis w ri) B
  obtain ⟨n,vn,_⟩ := am_total w rv g
  obtain ⟨p,sp,_⟩ := am_total w (ad_axis w sg) B
  obtain ⟨q,vq,_⟩ := am_total w rv i
  obtain ⟨b,rg,_⟩ := am_total w (ad_axis w ri) g
  obtain ⟨c,si,_⟩ := am_total w (ad_axis w sg) i
  have kn := ad_right w (an_group w) sv sg vn rg
  have bm := ag_distrib w (an_swap w bg) rg rm ri
  have kp := ag_distrib w (an_swap w bg) sg sp si
  have cq := ad_right w (an_group w) sv si vq ri
  exact ⟨z,m,n,p,q,az,rm,vn,az_difference w bm kz kn,sp,vq,an_swap w (az_difference w cq kz kp)⟩

#print axioms thermal_cut_increment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
