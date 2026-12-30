import BMoLossStride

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
variable {F G W : X → X → Prop}

/-- Sum the bound on the successive prefixes. At a step from a to b,
    the square increases by a+b and the right side by twice d times
    the new prefix plus twice d. -/
theorem bmo_loss_interval (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (di : F d i) (ni : ¬ SameRow Q i o)
    (dd : IntrinsicSum Q d d l) (total : BOTotal Q e o (BODiv Q e o F) n u)
    (nn : am_mul Q e o n n s) (lu : am_mul Q e o l u x) (ln : am_mul Q e o l n y)
    (xy : IntrinsicSum Q x y z) : Within Q e o s z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hl := count_add w hd hd dd
  refine total (fun a v => ∀ s x y z, am_mul Q e o a a s → am_mul Q e o l v x →
    am_mul Q e o l a y → IntrinsicSum Q x y z → Within Q e o s z) ?_ ?_ s x y z nn lu ln xy
  · intro a v ao vo s x y z aa lv la xy
    have hz := count_add w (count_mul w hl (rc_null vo) lv) (count_mul w hl (rc_null ao) la) xy
    exact ⟨z,hz,an_swap w ((rc_add_zero w ((am_zero w aa).mpr (.inl ao))).mpr am_refl)⟩
  intro a b v u ha ih ab step s x y z bb lu lb xy
  have hb := rc_succ ha ab
  obtain ⟨_,t,read,vt⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
  obtain ⟨r,_,aa⟩ := cd_mul w ha ha
  obtain ⟨h,_,prod⟩ := cd_mul w ha hb
  obtain ⟨c,sum⟩ := plus a b
  have square := az_rotate w (ag_distrib w ab aa (am_one_right w (cd_axis w ha)) prod)
    sum (ad_right w grp ab prod am_one_left bb)
  obtain ⟨A,lv,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨B,_,la⟩ := cd_mul w hl ha
  obtain ⟨C,AB⟩ := plus A B
  obtain ⟨g,dt,_⟩ := am_total w (cd_axis w hd) t
  obtain ⟨j,gd⟩ := plus g d
  have bj := bmo_loss_prefix w data pos hd nd di ni hb read dt gd
  obtain ⟨p,jj⟩ := plus j j
  have cp := bds_harmonic_add w (within_trans w ⟨e,count_one w,ab⟩ bj) bj sum jj
  obtain ⟨q,lt,_⟩ := am_total w (cd_axis w hl) t
  have ql := bp_grid w gd gd jj (ad_right w grp dd dt dt lt) dd
  have Cp := bp_grid w (ag_distrib w vt lv lt lu)
    (ag_distrib w ab la (am_one_right w (cd_axis w hl)) lb) xy AB ql
  exact bds_harmonic_add w (ih r A B C aa lv la AB) cp square Cp

/-- Once n reaches 4d the linear term can be absorbed. Thus
    n² ≤ 4d M_{DF}(n) at every such endpoint. -/
theorem bmo_loss_square (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (di : F d i) (ni : ¬ SameRow Q i o)
    (dd : IntrinsicSum Q d d l) (ll : IntrinsicSum Q l l j)
    (hn : rc_count Q e o n) (bound : Within Q e o j n)
    (total : BOTotal Q e o (BODiv Q e o F) n u)
    (nn : am_mul Q e o n n s) (ju : am_mul Q e o j u m) : Within Q e o s m := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hl := count_add w hd hd dd
  obtain ⟨t,lu,_⟩ := am_total w (cd_axis w hl) u
  obtain ⟨a,_,ln⟩ := cd_mul w hl hn
  obtain ⟨b,ta⟩ := plus t a
  have sb := bmo_loss_interval w data pos hd nd di ni dd total nn lu ln ta
  obtain ⟨c,bb⟩ := plus b b
  obtain ⟨v,_,jn⟩ := cd_mul w (count_add w hl hl ll) hn
  have mv := bp_grid w ta ta bb (ad_right w grp ll lu lu ju) (ad_right w grp ll ln ln jn)
  have vs := be_mono w hn bound (aq_comm w jn (cd_axis w hn)) nn
  obtain ⟨z,ms⟩ := plus m s
  have cz := bds_harmonic_add w (bo_inside w) vs mv ms
  obtain ⟨r,ss⟩ := plus s s
  exact bmo_loss_cancel w ss ms (within_trans w (bds_harmonic_add w sb sb ss bb) cz)

#print axioms bmo_loss_interval
#print axioms bmo_loss_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
