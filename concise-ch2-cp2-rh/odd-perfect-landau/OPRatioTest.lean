import OPRatioGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If u = a*v and the same total is both u+g and p*g+v, then
    multiplying the prime power reading by v gives that total.
    Both products agree after scaling by the predecessor of p. -/
theorem op_ratio_test (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (av : am_mul Q e o a v u)
    (hg : rc_count Q e o g) (ug : IntrinsicSum Q u g z)
    (pg : am_mul Q e o p g x) (xv : IntrinsicSum Q x v z) :
    am_mul Q e o b v z := by
  have law := an_group w
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nm : ¬ SameRow Q m o := fun mo =>
    hp.2.2.1 (am_rev ((rc_add_zero w mo).mp (an_swap w me)))
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨c,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨d,_,mb⟩ := cd_mul w hm hb
  obtain ⟨r,_,pu⟩ := cd_mul w hp.1 hu
  obtain ⟨y,hy,bv⟩ := cd_mul w hb hv
  obtain ⟨s,_,my⟩ := cd_mul w hm hy
  have sv := ad_right w law (op_geometric w hp pow power me pa mb)
    (am_compose w mb bv my) am_one_left (am_compose w pa av pu)
  obtain ⟨i,_,mu⟩ := cd_mul w hm hu
  obtain ⟨j,_,mg⟩ := cd_mul w hm hg
  obtain ⟨l,_,mz⟩ := cd_mul w hm (count_add w hu hg ug)
  have iu := ad_right w law me mu am_one_left pu
  have jg := ad_right w law me mg am_one_left pg
  obtain ⟨t,jv⟩ := law.reversible.toProbeSum.total j v
  have tu := law.cancel (az_rotate w (an_swap w jg) jv xv) (an_swap w ug) am_refl
  have lv := bezout_translate w ((ag_rows w am_refl am_refl tu).mp jv)
    (ag_distrib w ug mu mg mz) iu
  have sl := law.cancel (an_swap w sv) (an_swap w lv) am_refl
  exact am_move w bv am_refl am_refl ((am_cancel w nm my mz).mpr sl)

#print axioms op_ratio_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
