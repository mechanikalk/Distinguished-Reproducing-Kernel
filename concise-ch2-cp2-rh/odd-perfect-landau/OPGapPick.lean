import OPGapSpread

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

/-- For one fixed positive scale d and shift h, choose a full
    subinterval of width g in the interval of width 2g+1. The
    scaled subinterval contains no square shifted by h. -/
theorem op_gap_pick (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hh : rc_count Q e o h)
    (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e i) (ig : IntrinsicSum Q i g c)
    (dc : am_mul Q e o d c l) (ll : am_mul Q e o l l t) (th : IntrinsicSum Q t h r)
    (hx : rc_count Q e o x) (rx : Within Q e o r x) (xc : IntrinsicSum Q x c z) :
    ∃ a b j k, rc_count Q e o a ∧ rc_count Q e o b ∧ Within Q e o x a ∧ Within Q e o b z ∧
      IntrinsicSum Q a g b ∧ am_mul Q e o d a j ∧ am_mul Q e o d b k ∧ OPGapBand Q e o h j k := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hi := rc_succ hg ge
  have hc := count_add w hi hg ig
  have hl := count_mul w hd hc dc
  obtain ⟨p,xg⟩ := plus x g
  have hp := count_add w hx hg xg
  obtain ⟨q,xi⟩ := plus x i
  have hq := count_add w hx hi xi
  have pe := bezout_translate w ge xg xi
  have qg := bezout_translate w ig xi xc
  have hz := count_add w hx hc xc
  obtain ⟨s,hs,dx⟩ := cd_mul w hd hx
  obtain ⟨u,hu,dp⟩ := cd_mul w hd hp
  obtain ⟨v,_,dq⟩ := cd_mul w hd hq
  obtain ⟨y,_,dz⟩ := cd_mul w hd hz
  obtain ⟨j,hj,je⟩ := (rc_cases hd).resolve_left nd
  have xs := op_within_mul w hx (show Within Q e o e d from ⟨j,hj,an_swap w je⟩)
    (am_one_right w (cd_axis w hx)) (aq_comm w dx (cd_axis w hx))
  have uv := op_growth_three_scale w hd nd
    (show Smaller Q e o p q from ⟨e,count_one w,am_one_live w,pe⟩) dp dq
  rcases op_gap_halves w hh hs hu uv hl ll th (within_trans w rx xs)
      (ag_distrib w xc dx dc dz) with left|right
  · exact ⟨x,p,s,u,hx,hp,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,
      within_trans w ⟨e,count_one w,pe⟩ ⟨g,hg,qg⟩,xg,dx,dp,left⟩
  exact ⟨q,z,v,y,hq,hz,⟨i,hi,xi⟩,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,
    qg,dq,dz,right⟩

#print axioms op_gap_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
