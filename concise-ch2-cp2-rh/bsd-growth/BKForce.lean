import BKTail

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

theorem bk_upper (w : rw_marked Q e o f M D P) (box : Box Q e o x n) :
    Within Q e o x n := by
  obtain ⟨a,ha,le,xa|ax⟩ := box
  · obtain ⟨b,hb,ab⟩ := le
    exact ⟨b,hb,(ag_rows w (am_rev xa) am_refl am_refl).mp ab⟩
  exact within_trans w ⟨a,ha,an_swap w ax⟩
    (within_trans w ⟨a,ha,((an_group w).reversible.toProbeSum.zero (ra_origin w) a).1⟩ le)

/-- The forced tail z satisfies 2z=d(d+1). With n=2d the exact
    result after multiplying by sixteen is 2n²+4n. -/
theorem bk_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (four : am_mul Q e o a a b) (mag : am_mul Q e o b b m)
    (hd : rc_count Q e o d) (dn : IntrinsicSum Q d d n) (dc : IntrinsicSum Q d e c)
    (dt : am_mul Q e o d c t) (zz : IntrinsicSum Q z z t)
    (nn : am_mul Q e o n n s) (bn : am_mul Q e o b n k)
    (ss : IntrinsicSum Q s s j) (mz : am_mul Q e o m z v) : IntrinsicSum Q j k v := by
  have grp := an_group w
  have ha := rc_succ (count_one w) two
  have hb := count_mul w ha ha four
  obtain ⟨D,hD,dd⟩ := cd_mul w hd hd
  obtain ⟨l,_,al⟩ := cd_mul w ha hd
  have ln := grp.single (ad_right w grp two am_one_left am_one_left al) dn
  have ad := am_move w al am_refl am_refl ln
  have bD := aq_quad w ad ad four dd nn
  have Dt := ag_distrib w dc dd (am_one_right w (cd_axis w hd)) dt
  obtain ⟨p,az,_⟩ := am_total w (cd_axis w ha) z
  have pt := grp.single (ad_right w grp two am_one_left am_one_left az) zz
  obtain ⟨r,atT,_⟩ := am_total w (cd_axis w ha) t
  have bz := am_compose w four (am_move w az am_refl am_refl pt) atT
  obtain ⟨u,_,au⟩ := cd_mul w ha hD
  have Du := ad_right w grp two am_one_left am_one_left au
  have un := ag_distrib w Dt au ad atT
  obtain ⟨x,bx,_⟩ := am_total w (cd_axis w hb) u
  have xj := grp.single (ag_distrib w Du bD bD bx) ss
  obtain ⟨y,by',_⟩ := am_total w (cd_axis w hb) r
  have yv := am_congr w (am_compose w mag bz by') mz am_refl am_refl
  exact (ag_rows w xj am_refl yv).mp (ag_distrib w un bx bn by')

/-- At the one fixed magnification sixteen, passing the size test
    forces the first half of the spacing sum to be strictly negative.
    Its opposite after magnification is larger than the endpoint square. -/
theorem bk_force (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (four : am_mul Q e o a a b) (mag : am_mul Q e o b b m)
    (data : BOData Q e o F) (unit : F e e)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : IntrinsicSum Q d d n)
    (nn : am_mul Q e o n n s) (l : BOScan Q e o (BKAt Q e o F n) o d u)
    (total : BOTotal Q e o (BODiv Q e o F) n v)
    (mu : am_mul Q e o m u x) (mv : am_mul Q e o m v y) (test : Box Q e o y s) :
    ∃ p, rc_count Q e o p ∧ Smaller Q e o s p ∧ IntrinsicSum Q x p o := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hn := count_add w hd hd dn
  have ns := count_mul w hn hn nn
  have ha := rc_succ (count_one w) two
  have hb := count_mul w ha ha four
  have na := ri_two_live w two
  have nb := aq_live w four na na
  have nz : ¬ SameRow Q n o := fun no => nd (ro_proper w (roc_nonnegative w hd)
    (roc_nonnegative w hd) ((ag_rows w am_refl am_refl no).mp dn)).1
  obtain ⟨c,dc⟩ := plus d e
  obtain ⟨t,_,dt⟩ := cd_mul w hd (rc_succ hd dc)
  obtain ⟨z,hz,uz,zz⟩ := bk_split w data unit hd hd (bo_inside w) dn dc dt l total
  obtain ⟨k,hk,bn⟩ := cd_mul w hb hn
  obtain ⟨j,ss⟩ := plus s s
  obtain ⟨r,_,mz⟩ := cd_mul w (count_mul w hb hb mag) hz
  have jk := bk_scale w two four mag hd dn dc dt zz nn bn ss mz
  have xr := ag_distrib w uz mu mz mv
  obtain ⟨g,hg,yg⟩ := bk_upper w test
  obtain ⟨h,kg⟩ := plus k g
  have hh := count_add w hk hg kg
  have nh : ¬ SameRow Q h o := fun ho => aq_live w bn nb nz
    (ro_proper w (roc_nonnegative w hk) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl ho).mp kg)).1
  obtain ⟨p,sh⟩ := plus s h
  obtain ⟨q,rg⟩ := plus r g
  have xq := az_rotate w xr rg yg
  have sq := az_rotate w ss sh (az_rotate w jk kg rg)
  exact ⟨p,count_add w ns hh sh,⟨h,hh,nh,sh⟩,
    az_difference w (an_swap w xq) (grp.reversible.toProbeSum.zero (ra_origin w) s).2 sq⟩

#print axioms bk_upper
#print axioms bk_scale
#print axioms bk_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
