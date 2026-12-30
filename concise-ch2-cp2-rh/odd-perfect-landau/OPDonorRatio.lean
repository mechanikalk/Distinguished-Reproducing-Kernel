import OPViaTest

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

/-- Writing r = 3+s, the geometric identity gives
    (2+s)b + 1 = (3+s)a. Since a ≤ b, this forces 2b < 3a.
    A reverse comparison 3v ≤ 2p would give 3a ≤ 3jv ≤ 2b. -/
theorem op_donor_ratio (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (jv : am_mul Q e o j v u) (au : Within Q e o a u)
    (dp : am_mul Q e o d p x) (tv : am_mul Q e o t v y) : Smaller Q e o x y := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  apply (op_bound w (count_mul w ht hv tv) (count_mul w hd hp.1 dp)).resolve_left
  intro yx
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨g,_,db⟩ := cd_mul w hd hb
  obtain ⟨n,_,ta⟩ := cd_mul w ht ha
  obtain ⟨z,_,tu⟩ := cd_mul w ht (count_mul w hj hv jv)
  have xj := am_compose w dp pj db
  have yj := am_compose w tv (aq_comm w jv (cd_axis w hv)) tu
  have ng := within_trans w (op_within_mul w ht au ta tu)
    (op_within_mul w hj yx (aq_comm w yj (cd_axis w hj)) (aq_comm w xj (cd_axis w hj)))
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

#print axioms op_donor_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
