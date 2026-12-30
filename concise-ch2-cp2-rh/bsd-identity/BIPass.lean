import BSDReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {h g U H V G Y J : X}

/-- Feed one returned column back into the same two slots. Read the
    difference from the negative endpoint norm on the starting slot
    and the difference from blank on the other. HVMix changes both
    traversals. Interchange the slots for the other column. -/
def BIPass (Q : X → X → Prop) (e o n u h v g U H V G x j Y J : X) : Prop :=
  ∃ y, HVMix Q e o u h U H u v U V y Y ∧ IntrinsicSum Q y n x ∧
    HVMix Q e o u h U H h g H G j J

theorem bi_mix (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (v g V G : X) :
    ∃ x y, HVMix Q e o a b u h v g V G x y := by
  obtain ⟨x,first⟩ := combine_total w ra rb v g
  obtain ⟨r,second⟩ := combine_total w ra rb V G
  obtain ⟨s,third⟩ := combine_total w ru rh v g
  obtain ⟨y,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  exact ⟨x,y,first,r,s,second,third,rs⟩

theorem bi_pass (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h)
    (rU : Aligned Q e U) (rH : Aligned Q e H) (n v g V G : X) :
    ∃ x j Y J, BIPass Q e o n u h v g U H V G x j Y J := by
  obtain ⟨y,y',one⟩ := bi_mix w ru rh rU rH u v U V
  obtain ⟨j,j',two⟩ := bi_mix w ru rh rU rH h g H G
  obtain ⟨x,yn⟩ := (an_group w).reversible.toProbeSum.total y n
  exact ⟨x,j,y',j',y,one,yn,two⟩

theorem bi_reverse (w : rw_marked Q e o f M D P)
    (rh : Aligned Q e h) (rg : Aligned Q e g)
    (area : Area Q e o u h v g n) : Area Q e o g v h u n := by
  obtain ⟨a,b,ug,vh,sum⟩ := area
  exact ⟨a,b,aq_comm w ug rg,aq_comm w vh rh,sum⟩

/-- Each residual entry is the old reading multiplied by the sum of
    the two diagonal readings. No division or zero assumption. -/
theorem bi_factor (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h)
    (rg : Aligned Q e g) (area : Area Q e o u h v g n)
    (tr : IntrinsicSum Q u g c) (pass : BIPass Q e o n u h v g U H V G x j Y J) :
    am_mul Q e o c u x ∧ am_mul Q e o c h j := by
  obtain ⟨_,⟨⟨_,_,uu,hv,s₁⟩,_⟩,s₂,⟨_,_,uh,hg,s₃⟩,_⟩ := pass
  obtain ⟨_,_,ug,vh,add⟩ := area
  have rc := an_sum_axis w ru rg tr
  have add' := (ag_rows w (am_congr w (aq_comm w vh rh) hv am_refl am_refl)
    am_refl am_refl).mp add
  obtain ⟨_,cu,_⟩ := am_total w rc u
  obtain ⟨_,ch,_⟩ := am_total w rc h
  have first := ad_right w (an_group w) tr uu (aq_comm w ug rg) cu
  have second := ad_right w (an_group w) tr uh (aq_comm w hg rg) ch
  exact ⟨am_move w cu am_refl am_refl ((an_group w).single first (az_rotate w s₁ add' s₂)),
    am_move w ch am_refl am_refl ((an_group w).single second s₃)⟩

#print axioms BIPass
#print axioms bi_mix
#print axioms bi_pass
#print axioms bi_reverse
#print axioms bi_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
