import ThermalPairedReturn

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

/-- On the matched sphere m+v=1, m=v r, compare n q + 2vn
    with n and use m²+2v=1+v². This puts q strictly below m². -/
theorem thermal_trace_window (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (pg : ro_positive Q e o g)
    (rg : am_mul Q e o r g j) (nn : IntrinsicSum Q n n i) (lt : ro_less Q e o i j)
    (nq : am_mul Q e o n q l) (gl : IntrinsicSum Q g l n)
    (mv : IntrinsicSum Q m v e) (pv : ro_positive Q e o v) (vr : am_mul Q e o v r m) :
    ro_positive Q e o m ∧ ∃ k, am_mul Q e o m m k ∧ ro_less Q e o q k := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have rn := ad_axis w nq
  have rv := ad_axis w vr
  have rm := am_closed w vr (ad_axis w rg)
  obtain ⟨y,vi,_⟩ := am_total w rv i
  obtain ⟨_,vj,_⟩ := am_total w rv j
  obtain ⟨b,mg,_⟩ := am_total w rm g
  obtain ⟨_,vg,_⟩ := am_total w rv g
  have vm := am_move w vj am_refl am_refl (am_rev (am_assoc w vr rg mg vj))
  have bound := (ro_dilate w pv vi vm).mp lt
  have rise : ro_positive Q e o b := by
    obtain ⟨_,ph,hv⟩ := bound
    exact ro_rise w (ro_times w pv (ro_rise w pn.1 pn nn) vi).1 ph hv
  have pm : ro_positive Q e o m :=
    ⟨ro_quot w pg.1 rise.1 pg.2 mg,fun mo => rise.2 ((am_zero w mg).mpr (.inl mo))⟩
  have low : ro_less Q e o y g := ro_trans w bound
    ⟨_,ro_times w pv pg vg,ad_right w group mv mg vg am_one_left⟩
  obtain ⟨d,two⟩ := add e e
  obtain ⟨u,vd,_⟩ := am_total w rv d
  have nu := aq_comm w (aq_quad w (am_one_right w rv) ((ri_double w two).mpr nn)
    vd am_one_left vi) rn
  obtain ⟨h,vv,_⟩ := am_total w rv v
  obtain ⟨k,mm,_⟩ := am_total w rm m
  obtain ⟨a,eh⟩ := add e h
  have uk := norm_difference w (an_swap w mv) (an_swap w mv)
    am_one_left vv two vd eh mm
  obtain ⟨_,nk,_⟩ := am_total w rn k
  obtain ⟨_,nh,_⟩ := am_total w rn h
  obtain ⟨x,na,_⟩ := am_total w rn a
  have step := ag_distrib w uk nu nk na
  have high : ro_less Q e o n x :=
    ⟨_,ro_times w pn (ro_times w pv pv vv) nh,ag_distrib w eh (am_one_right w rn) nh na⟩
  obtain ⟨_,left⟩ := add l y
  have lower := (thermal_translate w left (an_swap w gl)).mp low
  exact ⟨pm,k,mm,(ro_dilate w pn nq nk).mpr
    ((thermal_translate w (an_swap w left) step).mpr (ro_trans w lower high))⟩

#print axioms thermal_trace_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
