import OPPartition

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

/-- Adding the same row to both sides preserves and reflects a counting gap. -/
theorem op_shift (w : rw_marked Q e o f M D P)
    (ax : IntrinsicSum Q a x u) (ay : IntrinsicSum Q a y v) :
    Within Q e o u v ↔ Within Q e o x y := by
  constructor
  · rintro ⟨k,hk,uk⟩
    obtain ⟨t,xk⟩ := (an_group w).reversible.toProbeSum.total x k
    have ty := (an_group w).cancel (az_rotate w ax xk uk) ay am_refl
    exact ⟨k,hk,(ag_rows w am_refl am_refl ty).mp xk⟩
  rintro ⟨k,hk,xk⟩
  exact ⟨k,hk,bezout_translate w xk ax ay⟩

/-- A lower bound on the multiplier gives a lower bound on the target sum. -/
theorem op_target_bound (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (dp : Within Q e o d p) (dx : am_mul Q e o d x a)
    (px : am_mul Q e o p x b) (bc : Within Q e o b c) : Within Q e o a c := by
  obtain ⟨y,hy,dy⟩ := dp
  obtain ⟨u,hu,yx⟩ := cd_mul w hy hx
  exact within_trans w ⟨u,hu,ad_right w (an_group w) dy dx yx px⟩ bc

/-- The two passes remove u and v. Cancelling each removed sum against
    its targets gives 2u ≤ a and 4v ≤ b. If b ≤ n, the perfect sum forces
    n ≤ u+v and u ≤ 2v. Then 4v ≤ n ≤ 3v forces v and n to vanish. -/
theorem op_excess (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (five : IntrinsicSum Q t d l)
    (tp : Within Q e o t p) (lq : Within Q e o l q)
    (perfect : IntrinsicSum Q n n s) (ua : IntrinsicSum Q u a s) (vb : IntrinsicSum Q v b a)
    (pu : am_mul Q e o p u r) (qv : am_mul Q e o q v k)
    (rs : Within Q e o r s) (ka : Within Q e o k a) : ¬ Within Q e o b n := by
  intro bn
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨i,_,du⟩ := cd_mul w hd hu
  obtain ⟨j,_,tu⟩ := cd_mul w ht hu
  have uu := ad_right w g two am_one_left am_one_left du
  have ui := ad_right w g (an_swap w three) am_one_left du tu
  have ia := (op_shift w ui ua).mp (op_target_bound w hu tp tu pu rs)
  obtain ⟨x,_,dv⟩ := cd_mul w hd hv
  obtain ⟨y,_,tv⟩ := cd_mul w ht hv
  obtain ⟨z,_,lv⟩ := cd_mul w (count_add w ht hd five) hv
  have vv := ad_right w g two am_one_left am_one_left dv
  have xv := ad_right w g three dv am_one_left tv
  have yx := ad_right w g five tv dv lv
  obtain ⟨m,yv⟩ := plus y v
  have vm := az_rotate w vv (an_swap w yv) (an_swap w yx)
  have mb := (op_shift w vm vb).mp (op_target_bound w hv lq lv qv ka)
  obtain ⟨h,uv⟩ := plus u v
  obtain ⟨j',nb⟩ := plus n b
  have bh := az_rotate w (an_swap w vb) (an_swap w uv) (an_swap w ua)
  have nh := (op_shift w (an_swap w nb) bh).mp ((op_shift w nb perfect).mpr bn)
  obtain ⟨c,ux⟩ := plus u x
  have vc := az_rotate w vv (an_swap w uv) (an_swap w ux)
  have ac := (op_shift w vb vc).mpr (within_trans w bn nh)
  have ux' := (op_shift w uu ux).mp (within_trans w ia ac)
  have ny := within_trans w nh ((op_shift w (an_swap w uv) (an_swap w xv)).mpr ux')
  have my := within_trans w mb (within_trans w bn ny)
  have my' := count_bound_antisymm w my ⟨v,hv,yv⟩
  have vo := g.cancel yv (g.reversible.toProbeSum.zero (ra_origin w) y).2 my'
  obtain ⟨r',hr,nr⟩ := ny
  exact nn (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hr)
    ((ag_rows w am_refl am_refl ((am_zero w tv).mpr (.inr vo))).mp nr)).1

#print axioms op_shift
#print axioms op_target_bound
#print axioms op_excess
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
