import OPFactorGap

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

/-- The common endpoint gives r ≤ u. If t reached k + 1, the product
    2pt would exceed 2m(k + 1), yet r² + 1 lies below that bound. -/
theorem op_gap_limit (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hu : rc_count Q e o u) (mu : IntrinsicSum Q m u x)
    (uu : am_mul Q e o u u h) (he : IntrinsicSum Q h e i) (hk : rc_count Q e o k)
    (ke : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l j) (mj : am_mul Q e o m j b)
    (small : Within Q e o i b) (hp : rc_count Q e o p) (mp : Smaller Q e o m p)
    (hr : rc_count Q e o r) (pr : IntrinsicSum Q p r x) (rr : am_mul Q e o r r a)
    (ae : IntrinsicSum Q a e s) (ht : rc_count Q e o t) (tt : IntrinsicSum Q t t g)
    (pg : am_mul Q e o p g s) : Within Q e o t k := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨d,hd,nd,md⟩ := mp
  obtain ⟨y,mr⟩ := plus m r
  have yx := (op_shift w (an_swap w mr) (an_swap w pr)).mpr ⟨d,hd,md⟩
  have ru := (op_shift w mr mu).mp yx
  obtain ⟨z,_,ur⟩ := cd_mul w hu hr
  have ah := op_target_bound w hr ru rr ur (op_within_mul w hu ru ur uu)
  have si := (op_shift w (an_swap w ae) (an_swap w he)).mpr ah
  apply (op_bound w ht hk).resolve_right
  rintro ⟨c,hc,nc,kc⟩
  obtain ⟨n,hn,ne⟩ := (rc_cases hc).resolve_left nc
  have ln := bezout_translate w (an_swap w ne) ke kc
  obtain ⟨v,nn⟩ := plus n n
  have jg : Within Q e o j g := ⟨v,count_add w hn hn nn,raq_medial w ln ln ll nn tt⟩
  have hl := rc_succ hk ke
  have hj := count_add w hl hl ll
  have nj : ¬ SameRow Q j o := fun jo => roc_live w hk ke
    (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl jo).mp ll)).1
  obtain ⟨q,_,pj⟩ := cd_mul w (count_add w hm hd md) hj
  obtain ⟨w',hw,dj⟩ := cd_mul w hd hj
  have bq : Smaller Q e o b q := ⟨w',hw,aq_live w dj nd nj,ad_right w law md mj dj pj⟩
  exact read_no_back w bq (within_trans w (op_within_mul w hp jg pj pg) (within_trans w si small))

#print axioms op_gap_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
