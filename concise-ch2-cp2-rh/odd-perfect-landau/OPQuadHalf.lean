import OPQuadFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At j = (r−1)+r we have 3r ≤ 2j. Thus A ≤ ri gives
    3A ≤ 2v, and eight copies of v suffice for twelve of A. -/
theorem op_quad_half {L N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e L) (tt : am_mul Q e o t t N)
    (hr : CountPrime Q e o r) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (lr : IntrinsicSum Q l r j) (nj : Within Q e o N j)
    (hi : rc_count Q e o i) (ri : am_mul Q e o r i p) (ap : Within Q e o a p)
    (ji : am_mul Q e o j i v) (hv : rc_count Q e o v) (jv : am_mul Q e o j v u)
    (ta : am_mul Q e o t a x) (lx : am_mul Q e o L x y) : Within Q e o y u := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hL := rc_succ ht four
  have nl : ¬ SameRow Q l o := fun lo => hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨s,hs,se⟩ := (rc_cases hl).resolve_left nl
  obtain ⟨g,ll⟩ := plus l l
  obtain ⟨m,rr⟩ := plus r r
  obtain ⟨b,jj⟩ := plus j j
  obtain ⟨h,_,tr⟩ := cd_mul w ht hr.1
  have mr := ad_right w law three ((ri_double w two).mpr rr) am_one_left tr
  have gm := raq_medial w lr lr ll rr jj
  have rg := (op_shift w le ll).mpr (show Within Q e o e l from ⟨s,hs,an_swap w se⟩)
  have hb := (op_shift w mr (an_swap w gm)).mpr rg
  obtain ⟨a',_,tp⟩ := cd_mul w ht (count_mul w hr.1 hi ri)
  obtain ⟨n,hn,dv⟩ := cd_mul w hd hv
  have xn := within_trans w (op_within_mul w ht ap ta tp)
    (op_within_mul w hi hb (aq_comm w (am_compose w tr ri tp) (cd_axis w hi))
      (aq_comm w (am_compose w ((ri_double w two).mpr jj) ji dv) (cd_axis w hi)))
  obtain ⟨q,_,ld⟩ := cd_mul w hL hd
  have dl := (ri_double w two).mp (aq_comm w ld (cd_axis w hd))
  obtain ⟨z,six⟩ := plus t t
  have ttz := ad_right w law three ((ri_double w two).mpr six) am_one_left tt
  obtain ⟨k,seven⟩ := plus t L
  have kd := bezout_translate w (an_swap w three) (bezout_translate w four six seven) ttz
  have ke := bezout_translate w four (an_swap w seven) dl
  have qj := within_trans w ((op_shift w ke kd).mpr
    (show Within Q e o e d from ⟨e,one,two⟩)) nj
  obtain ⟨w',_,ln⟩ := cd_mul w hL hn
  exact within_trans w (op_within_mul w hL xn lx ln)
    (op_within_mul w hv qj (aq_comm w (am_compose w ld dv ln) (cd_axis w hv))
      (aq_comm w jv (cd_axis w hv)))

#print axioms op_quad_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
