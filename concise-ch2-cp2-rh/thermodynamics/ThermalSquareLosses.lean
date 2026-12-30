import ThermalTestResidual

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

/-- Subtracting either transported upper reading from the squared
    reading isolates the opposite total. The same square serves both
    equations even when the trial totals have no assigned sign. -/
theorem thermal_square_losses (w : rw_marked Q e o f M D P)
    (sv : IntrinsicSum Q S V R) (rr : am_mul Q e o R R r) (ss : am_mul Q e o S S s)
    (rd : IntrinsicSum Q R d e) (sg : IntrinsicSum Q S g e)
    (vd : am_mul Q e o V d x) (vg : am_mul Q e o V g y)
    (loss : StepLoss Q e o R S Y B A F) :
    ∃ C G m n j k h, StepLoss Q e o r s Y B C G ∧
      am_mul Q e o R A m ∧ am_mul Q e o S A n ∧
      am_mul Q e o x Y j ∧ am_mul Q e o y B k ∧
      IntrinsicSum Q m k h ∧ IntrinsicSum Q n j h ∧ IntrinsicSum Q A h C := by
  obtain ⟨C,G,m,k,_,h,rm,vk,_,mk,ah,_,prod⟩ := thermal_loss_product w sv rr ss loss loss
  obtain ⟨p,q,i,ry,sb,qf,af,pi⟩ := loss
  have di := (thermal_difference w (ad_axis w rr) rd).mp ⟨p,ry,pi⟩
  have gf := (thermal_difference w (ad_axis w ss) sg).mp ⟨q,sb,qf⟩
  obtain ⟨a,va,_⟩ := am_total w (ad_axis w vd) A
  obtain ⟨n,sn,_⟩ := am_total w (ad_axis w ss) A
  obtain ⟨j,vj,_⟩ := am_total w (ad_axis w vd) i
  have na := ad_right w (an_group w) sv sn va rm
  have ak := ag_distrib w af va vk vj
  exact ⟨C,G,m,n,j,k,h,prod,rm,sn,am_compose w vd di vj,am_compose w vg gf vk,
    mk,az_rotate w na ak mk,ah⟩

#print axioms thermal_square_losses
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
