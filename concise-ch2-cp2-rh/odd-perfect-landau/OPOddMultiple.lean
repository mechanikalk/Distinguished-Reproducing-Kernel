import OPDonorUnequal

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

/-- Two copies fit in any proper positive multiple. At an odd
    endpoint the remainder is nonzero and carries another copy. -/
theorem op_odd_multiple (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (ha : rc_count Q e o a) (odd : ¬ CountDvd Q e o d v)
    (av : CountDvd Q e o a v) (ne : ¬ SameRow Q v a)
    (ta : am_mul Q e o t a c) : Within Q e o c v := by
  have hd := rc_succ (count_one w) two
  obtain ⟨b,_,da⟩ := cd_mul w hd ha
  obtain ⟨j,hj,bj⟩ := op_twice w ha (fun vo => odd (cd_zero w hd vo)) av ne
    ((ri_double w two).mp da)
  have aj := cd_diff w ha hj ⟨d,hd,aq_comm w da (cd_axis w ha)⟩ av bj
  have nj : ¬ SameRow Q j o := fun jo =>
    odd ⟨a,ha,am_move w da am_refl am_refl ((rc_add_zero w jo).mp bj)⟩
  exact (op_shift w (ad_right w (an_group w) three da am_one_left ta) bj).mpr
    (divisor_within w ha nj aj)

/-- Compare both sides of the geometric identity after
    removing r−3 copies. -/
theorem op_power_odd_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (db : am_mul Q e o d b g) (ta : am_mul Q e o t a n) : Smaller Q e o g n := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  apply (op_bound w (count_mul w (rc_succ hd three) ha ta) (count_mul w hd hb db)).resolve_left
  intro ng
  obtain ⟨f',five⟩ := plus t d
  obtain ⟨s,hs,ts⟩ := (op_odd_prime_gap w two three five hr odd).1
  obtain ⟨m,sd⟩ := plus s d
  have me := bezout_translate w three sd (an_swap w ts)
  obtain ⟨i,_,sa⟩ := cd_mul w hs ha
  obtain ⟨l,_,sb⟩ := cd_mul w hs hb
  obtain ⟨c,_,ra⟩ := cd_mul w hr.1 ha
  obtain ⟨q,_,mb⟩ := cd_mul w (count_add w hs hd sd) hb
  have qe := op_geometric w hr pow power me ra mb
  have il := op_within_mul w hs (op_sum_bound w power) sa sb
  have in' := ad_right w law (an_swap w ts) sa ta ra
  have lg := ad_right w law sd sb db mb
  obtain ⟨v',ig⟩ := plus i g
  exact read_no_back w ⟨e,count_one w,am_one_live w,qe⟩
    (within_trans w ((op_shift w in' ig).mpr ng)
      ((op_shift w (an_swap w ig) (an_swap w lg)).mpr il))

#print axioms op_odd_multiple
#print axioms op_power_odd_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
