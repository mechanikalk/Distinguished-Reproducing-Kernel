import OPNonaLengthCube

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

/-- With L = 2j, the bound c ≤ (9L)² gives 2c ≤ 8(10j)².
    The doubling comparison at length j then gives 4c ≤ 2^j. -/
theorem op_nona_growth_half {F E N L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (gg : am_mul Q e o F F g) (dl : am_mul Q e o d l E) (tt : am_mul Q e o t t N)
    (jj : IntrinsicSum Q j j L) (big : Within Q e o g j)
    (hc : rc_count Q e o c) (bound : Within Q e o c n)
    (nl : am_mul Q e o N L m) (square : am_mul Q e o m m n)
    (ec : am_mul Q e o l c u) :
    ∃ y, rc_count Q e o y ∧ rpow_at Q e o d j y ∧ Within Q e o u y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have nF := roc_live w hl five
  have hg := count_mul w hF hF gg
  obtain ⟨q,hq,gq⟩ := id big
  have hj := count_add w hg hq gq
  have nj : ¬ SameRow Q j o := fun jo => aq_live w gg nF nF
    (ro_proper w (roc_nonnegative w hg) (roc_nonnegative w hq) ((ag_rows w am_refl am_refl jo).mp gq)).1
  obtain ⟨i,hi,ij⟩ := (rc_cases hj).resolve_left nj
  obtain ⟨S,seven⟩ := plus t l
  obtain ⟨s,six⟩ := plus t t
  obtain ⟨b,eleven⟩ := plus N d
  obtain ⟨_,T,_,_,_,nt,df,_,_⟩ := op_nine_scale w two three four
    (az_rotate w four two five) six seven tt eleven
  have hT := count_mul w hd hF df
  obtain ⟨x,hx,tx⟩ := cd_mul w hT hj
  obtain ⟨v,hv,xx⟩ := cd_mul w hx hx
  obtain ⟨r,_,tv⟩ := cd_mul w hT hv
  obtain ⟨h,_,di,_⟩ := rpow_total w (cd_axis w hd) hi
  obtain ⟨z,hz,_,rz⟩ := op_growth_five_double w two three four five gg df ij di tx xx tv big
  obtain ⟨a,ha,dx⟩ := cd_mul w hd hx
  have jd := aq_comm w ((ri_double w two).mpr jj) (cd_axis w hj)
  have ta := op_reassociate w tx jd (aq_comm w dx (cd_axis w hx))
  obtain ⟨B,_,lv⟩ := cd_mul w hl hv
  have dd := op_four w two three four
  have aa := aq_quad w dd xx dx dx lv
  have hL := count_add w hj hj jj
  have hm := count_mul w (count_mul w ht ht tt) hL nl
  have ma := op_within_mul w hL ⟨e,one,nt⟩ (aq_comm w nl (cd_axis w hL)) (aq_comm w ta (cd_axis w hL))
  have cb := within_trans w bound (op_mul_limits w ha hm ma ma square aa)
  obtain ⟨C,_,dc⟩ := cd_mul w hd hc
  obtain ⟨R,_,ev⟩ := cd_mul w (count_mul w hd hl dl) hv
  have et := op_within_mul w hd ⟨e,one,five⟩ dl df
  have cr := op_target_bound w hv et ev tv (show Within Q e o r h from ⟨z,hz,rz⟩)
  have ch := within_trans w (op_within_mul w hd cb dc (op_reassociate w dl lv ev)) cr
  obtain ⟨y,hy,dy⟩ := cd_mul w hd (op_period_power_count w hd di)
  exact ⟨y,hy,rpow_succ di ij dy,op_within_mul w hd ch (op_reassociate w dd dc ec) dy⟩

#print axioms op_nona_growth_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
