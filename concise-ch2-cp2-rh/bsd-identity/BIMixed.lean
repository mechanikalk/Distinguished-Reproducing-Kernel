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
variable {e o f u g h v U G H V t s y j : X}

/-- At a trace zero the two mixed contributions on the diagonal
    differ from the trace change times u by opposite areas. -/
theorem bi_mixed_diag (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (_rg : Aligned Q e g) (_rh : Aligned Q e h) (rv : Aligned Q e v)
    (rU : Aligned Q e U) (rG : Aligned Q e G) (_rH : Aligned Q e H) (rV : Aligned Q e V)
    (root : IntrinsicSum Q u g o) (chg : IntrinsicSum Q U G t)
    (a1 : Area Q e o U H v g s) (a2 : Area Q e o V G u h s)
    (mix : HVMix Q e o u h U H u v U V y j) : am_mul Q e o t u j := by
  obtain ⟨_,_,Ug,vH,one⟩ := a1
  obtain ⟨_,_,Vh,uG,two⟩ := a2
  obtain ⟨_,_,_,⟨_,_,uU,hV,left⟩,⟨_,_,Uu,Hv,right⟩,sum⟩ := mix
  have first := (ag_rows w (am_congr w vH (aq_comm w Hv rv) am_refl am_refl)
    am_refl am_refl).mp one
  have second := (ag_rows w am_refl am_refl
    (am_congr w Vh (aq_comm w hV rV) am_refl am_refl)).mp two
  have neg := defect_assoc w right first (ag_distrib w root Uu Ug (am_zero_right w rU))
  obtain ⟨m,ut,_⟩ := am_total w ru t
  have pos := defect_assoc w (ag_distrib w chg uU uG ut) second left
  have last := az_rotate w pos (an_swap w neg) sum
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact am_move w (aq_comm w ut (an_sum_axis w rU rG chg)) am_refl am_refl
    ((an_group w).single (zero m).2 last)

/-- Off the diagonal the two terms involving H add to zero. -/
theorem bi_mixed_off (w : rw_marked Q e o f M D P)
    (_ru : Aligned Q e u) (rg : Aligned Q e g) (_rh : Aligned Q e h) (_rv : Aligned Q e v)
    (rU : Aligned Q e U) (rG : Aligned Q e G) (_rH : Aligned Q e H) (_rV : Aligned Q e V)
    (root : IntrinsicSum Q u g o) (chg : IntrinsicSum Q U G t)
    (mix : HVMix Q e o u h U H h g H G y j) : am_mul Q e o t h j := by
  obtain ⟨_,_,_,⟨_,_,uH,hG,left⟩,⟨_,_,Uh,Hg,right⟩,sum⟩ := mix
  have grp := an_group w
  obtain ⟨m,th,_⟩ := am_total w (an_sum_axis w rU rG chg) h
  have blank := ad_right w grp root uH (aq_comm w Hg rg) am_zero_left
  have prod := ad_right w grp chg Uh (aq_comm w hG rG) th
  have last := raq_medial w left (an_swap w right) blank (an_swap w prod) sum
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  exact am_move w th am_refl am_refl (grp.single (zero m).1 last)

/-- Exchanging both row and column labels reverses each mixed area,
    so the two new areas still have one common reading. -/
theorem bi_mixed_swap (w : rw_marked Q e o f M D P)
    (_ru : Aligned Q e u) (rg : Aligned Q e g) (rh : Aligned Q e h) (_rv : Aligned Q e v)
    (_rU : Aligned Q e U) (rG : Aligned Q e G) (rH : Aligned Q e H) (_rV : Aligned Q e V)
    (a1 : Area Q e o U H v g s) (a2 : Area Q e o V G u h s) :
    ∃ l, Area Q e o G V h u l ∧ Area Q e o H U g v l := by
  obtain ⟨_,b,Ug,vH,one⟩ := a1
  obtain ⟨_,d,Vh,uG,two⟩ := a2
  obtain ⟨l,sl,_⟩ := (an_group w).inverse s
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨l,⟨_,_,aq_comm w uG rG,aq_comm w Vh rh,defect_assoc w two sl (zero d).2⟩,
    ⟨_,_,aq_comm w vH rH,aq_comm w Ug rg,defect_assoc w one sl (zero b).2⟩⟩

#print axioms bi_mixed_diag
#print axioms bi_mixed_off
#print axioms bi_mixed_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
