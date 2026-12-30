import AbcParcelLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i l n q r t x y z C : X}

/-- For the larger summand b, coprimality and c > 3 force b ≥ 3.
    With d = u+3 we have c ≤ b² and d ≤ b(u+1) ≤ b·b^u. -/
theorem abc_lift_leg (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (sum : IntrinsicSum Q a b c) (cop : CountCoprime Q e o a b) (ab : Within Q e o a b)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l) (big : Smaller Q e o l c)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (ii : IntrinsicSum Q i i t)
    (td : IntrinsicSum Q t e d) (bd : rpow_at Q e o b d y) (cd' : am_mul Q e o c d C) :
    Within Q e o C y := by
  have ph := abc_leg_two_prime w two
  have lb : Within Q e o l b := by
    refine abc_occurrence_succ w ((abc_order w hb ph.1).resolve_left ?_) three
    intro bh
    have ah := within_trans w ab bh
    rcases odd_upper w two ah with ae|a2
    · exact read_no_back w big (abc_slope_add w ae bh sum (an_swap w three))
    rcases odd_upper w two bh with be|b2
    · exact read_no_back w big (abc_slope_add w ah be sum three)
    have self := cd_self w ph.1
    exact ph.2.2.1 (cop h ph.1 (cd_move w self am_refl (am_rev a2))
      (cd_move w self am_refl (am_rev b2)))
  have hb' := within_trans w (show Within Q e o h l from ⟨e,count_one w,three⟩) lb
  have eb := within_trans w (show Within Q e o e h from ⟨e,count_one w,two⟩) hb'
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,hj,ji⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨u,jj⟩ := plus j j
  obtain ⟨v,uv⟩ := plus u e
  have hu := count_add w hj hj jj
  have hv := rc_succ hu uv
  have uh := raq_medial w ji ji jj two ii
  have vd := (rc_add_step w uv (an_swap w uh)).mpr td
  obtain ⟨B,bU,hB,_⟩ := abc_power w hb nb hu
  obtain ⟨H,hU,_⟩ := abc_power w ph.1 ph.2.1 hu
  have vH := abc_occurrence_succ w (abc_occurrence_growth w ph hU) uv
  have vB := within_trans w vH (abc_power_mono w ph.1 hb hb' hU bU)
  obtain ⟨k,_,bu⟩ := cd_mul w hb hu
  obtain ⟨m,_,bv⟩ := cd_mul w hb hv
  obtain ⟨g,hg,bB⟩ := cd_mul w hb hB
  have uk := abc_mul_mono w (count_one w) hu eb (abc_within_self w u) am_one_left bu
  have dm := abc_slope_add w uk lb (az_rotate w uh three td)
    (ag_distrib w uv bu (am_one_right w (cd_axis w hb)) bv)
  have dg := within_trans w dm (abc_mul_mono w hb hB (abc_within_self w b) vB bv bB)
  obtain ⟨T,_,hbT⟩ := cd_mul w ph.1 hb
  obtain ⟨W,_,bb⟩ := cd_mul w hb hb
  have cT := abc_slope_add w ab (abc_within_self w b) sum ((ri_double w two).mp hbT)
  have cW := within_trans w cT (abc_mul_mono w ph.1 hb hb' (abc_within_self w b) hbT bb)
  have bW := rpow_succ (rpow_one w (cd_axis w hb)) two bb
  have bg := rpow_succ bU uv bB
  exact abc_mul_mono w (count_add w ha hb sum) hg cW dg cd' ((rpow_add_iff w bW bg vd).mp bd)

/-- The larger powered term alone covers d copies of c. The
    other term is positive, giving a strict inequality for q. -/
theorem abc_lift_size (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e h)
    (three : IntrinsicSum Q h e l) (big : Smaller Q e o l c)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y) (xy : IntrinsicSum Q x y z)
    (hq : rc_count Q e o q) (cq : am_mul Q e o c q z) : Smaller Q e o d q := by
  obtain ⟨ha,hb,na,nb,cop,sum,_⟩ := point
  have hc := count_add w ha hb sum
  have hd := rpow_count ad
  obtain ⟨W,_,cd'⟩ := cd_mul w hc hd
  refine (abc_order w hq hd).resolve_left ?_
  intro qd
  have zW := abc_mul_mono w hc hd (abc_within_self w c) qd cq cd'
  rcases abc_order w ha hb with ab|⟨g,hg,_,bg⟩
  · have Wy := abc_lift_leg w ha hb nb sum cop ab two three big hi ni ii td bd cd'
    exact read_no_back w ⟨x,abc_power_count w ha ad,abc_power_live w ha na ad,an_swap w xy⟩
      (within_trans w zW Wy)
  have Wx := abc_lift_leg w hb ha na (an_swap w sum) (fun p hp pb pa => cop p hp pa pb)
    ⟨g,hg,bg⟩ two three big hi ni ii td ad cd'
  exact read_no_back w ⟨y,abc_power_count w hb bd,abc_power_live w hb nb bd,xy⟩
    (within_trans w zW Wx)

#print axioms abc_lift_leg
#print axioms abc_lift_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
