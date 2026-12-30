import AbcSliceLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i t x y z : X}

/-- Advancing the odd exponent s by two yields
    a^(s+2) + b^(s+2) + ab(a^s + b^s) = c(a^(s+1) + b^(s+1)).
    Removing the known multiple of c leaves the next sum of powers. -/
theorem abc_odd_power_divides (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y)
    (xy : IntrinsicSum Q x y z) : CountDvd Q e o c z := by
  have hc := count_add w ha hb ab
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  refine rc_induct hi (fun j => ∀ k l u v h, IntrinsicSum Q j j k → IntrinsicSum Q k e l →
    rpow_at Q e o a l u → rpow_at Q e o b l v → IntrinsicSum Q u v h → CountDvd Q e o c h)
    ?_ ?_ t d x y z ii td ad bd xy
  · intro j jo k l u v h jj kl au bv uv
    have ko := am_trans (am_rev ((rc_add_zero w jo).mp jj)) jo
    have el := (rc_add_zero w ko).mp (an_swap w kl)
    have sameA := rpow_congr w (rpow_one w (cd_axis w ha)) au am_refl el
    have sameB := rpow_congr w (rpow_one w (cd_axis w hb)) bv am_refl el
    exact cd_move w (cd_self w hc) am_refl
      (group.single ((ag_rows w sameA sameB am_refl).mp ab) uv)
  intro j J hj prev jJ k l u v h JJ kl au bv uv
  obtain ⟨r,jj⟩ := plus j j
  obtain ⟨s,rs⟩ := plus r e
  obtain ⟨D',two⟩ := plus e e
  have sk := (rc_add_step w two rs).mp (raq_medial w jJ jJ jj two JJ)
  have hs := rc_succ (count_add w hj hj jj) rs
  obtain ⟨A,_,as',_⟩ := rpow_total w (cd_axis w ha) hs
  obtain ⟨B,_,bs,_⟩ := rpow_total w (cd_axis w hb) hs
  obtain ⟨C,AB⟩ := plus A B
  have cC := prev r s A B C jj rs as' bs AB
  have hA := abc_power_count w ha as'
  have hB := abc_power_count w hb bs
  have hC := count_add w hA hB AB
  obtain ⟨U,hU,aA⟩ := cd_mul w ha hA
  obtain ⟨V,hV,bB⟩ := cd_mul w hb hB
  have aU := (rpow_step w (rpow_succ as' sk aA) kl).mp au
  have bV := (rpow_step w (rpow_succ bs sk bB) kl).mp bv
  obtain ⟨p,_,bU⟩ := cd_mul w hb hU
  obtain ⟨q,_,aV⟩ := cd_mul w ha hV
  obtain ⟨L,_,cU⟩ := cd_mul w hc hU
  obtain ⟨R,_,cV⟩ := cd_mul w hc hV
  obtain ⟨S,LR⟩ := plus L R
  have up := ad_right w group ab aU bU cU
  have vq := ad_right w group (an_swap w ab) bV aV cV
  obtain ⟨m,hm,mul⟩ := cd_mul w ha hb
  obtain ⟨T,_,mC⟩ := cd_mul w hm hC
  have mA := am_compose w (aq_comm w mul (cd_axis w hb)) aA bU
  have mB := am_compose w mul bB aV
  have hT := raq_medial w up vq uv (ag_distrib w AB mA mB mC) LR
  have cT := cd_trans w cC ⟨m,hm,aq_comm w mC (cd_axis w hC)⟩
  have cS : CountDvd Q e o c S := cd_add w ⟨U,hU,cU⟩ ⟨V,hV,cV⟩ LR
  have hh := count_add w (abc_power_count w ha au) (abc_power_count w hb bv) uv
  exact cd_diff w hc hh cT cS (an_swap w hT)

#print axioms abc_odd_power_divides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
