import HVMix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u h v g U H V G s m b b' y j y' j' : X}

/-- Pair the crossed contributions. One pair gives the shared mixed
    area and the other cancels it. -/
theorem hv_cross (w : rw_marked Q e o f M D P)
    (ub : IntrinsicSum Q u b o) (ub' : IntrinsicSum Q U b' o)
    (a1 : Area Q e o U H v g s) (a2 : Area Q e o V G u h s)
    (mix : HVMix Q e o v b V b' h g H G j j') : SameRow Q j' o := by
  obtain ⟨_,a,Ug,vH,one⟩ := a1
  obtain ⟨_,_,Vh,uG,two⟩ := a2
  obtain ⟨_,_,_,⟨_,_,vH',bG,left⟩,⟨_,c,Vh',bg,right⟩,sum⟩ := mix
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have first := (ag_rows w (am_congr w vH' vH am_refl am_refl) am_refl am_refl).mp left
  have second := (ag_rows w (am_congr w Vh' Vh am_refl am_refl) am_refl am_refl).mp right
  obtain ⟨t,cross⟩ := grp.reversible.toProbeSum.total a c
  have st := az_rotate w (an_swap w one) cross (ad_right w grp ub' Ug bg am_zero_left)
  have other := defect_assoc w (an_swap w two) (ad_right w grp ub uG bG am_zero_left) (zero s).2
  exact grp.single (raq_medial w first (an_swap w second) cross (an_swap w other) sum)
    (an_swap w st)

/-- The ordinary double pass returns to the blank position and the
    negative norm. Both changed readings return to the blank row. -/
theorem hv_end (w : rw_marked Q e o f M D P)
    (rv : Aligned Q e v) (rV : Aligned Q e V)
    (ru : Aligned Q e u) (rU : Aligned Q e U)
    (ub : IntrinsicSum Q u b o) (ub' : IntrinsicSum Q U b' o)
    (area : Area Q e o u h v g m)
    (a1 : Area Q e o U H v g s) (a2 : Area Q e o V G u h s)
    (pos : HVMix Q e o v b V b' u v U V y y')
    (flux : HVMix Q e o v b V b' h g H G j j') :
    SameRow Q y o ∧ IntrinsicSum Q m j o ∧ SameRow Q y' o ∧ SameRow Q j' o := by
  obtain ⟨yo,mj⟩ := double_column w rv ub area pos.1 flux.1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨a,Uv,_⟩ := am_total w rU v
  obtain ⟨c,Vu,_⟩ := am_total w rV u
  have one : Area Q e o U U v v o := ⟨a,a,Uv,aq_comm w Uv rv,(zero a).2⟩
  have two : Area Q e o V V u u o := ⟨c,c,Vu,aq_comm w Vu ru,(zero c).2⟩
  exact ⟨yo,mj,hv_cross w ub ub' one two pos,hv_cross w ub ub' a1 a2 flux⟩

#print axioms hv_cross
#print axioms hv_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
