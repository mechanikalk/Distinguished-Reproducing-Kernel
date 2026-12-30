import OPFiveLengthRoot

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

/-- In the multiplier-five comparison, 25 divides the square root
    of m. Cancelling a single five in 2m=5σ(p^k) leaves three
    fives in the reading, hence in the even length k+1. -/
theorem op_five_length_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pq : CongruentCount Q e o q p e) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a h b) (base : DivisorRead Q e o m c u)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (om : ¬ CountDvd Q e o d m)
    (qa : am_mul Q e o q a u) (qb : am_mul Q e o q b z) (mm : IntrinsicSum Q m m z)
    (ke : IntrinsicSum Q k e j) (qq : am_mul Q e o q q r) (qr : am_mul Q e o q r v) :
    CountDvd Q e o v j ∧ CountDvd Q e o d j := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hq := op_five_prime w two three four five
  have dt := az_rotate w (az_rotate w three two four) three five
  have qd := fixed_small_nonmultiple w hq.1 hq.2.1 hd nd
    ⟨t,rc_succ hd three,roc_live w hd three,dt⟩
  have hm := count_mul w hy hy yy
  have hb := (count_read_counts w power.2).2.2
  have dm := (ri_double w two).mpr mm
  have db := op_peel w hq hb qb hd qd ⟨m,hm,dm⟩
  have dj := residue_dvd_transport w hd (op_power_residue w hp pow power hd nd
    (op_odd w two hp.1 odd) ke) db
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨q,hq.1,aq_comm w qb (cd_axis w hb)⟩))
  have pl := (op_both_classes w two three four hp odd pow power db miss).1
  have qm := (count_euclid w hq hd hm dm ⟨b,hb,qb⟩).resolve_left qd
  have oq : ¬ CountDvd Q e o d q := fun dq => om (cd_trans w dq qm)
  have ry := op_five_length_root w two three four five hp pl pow base qa hy yy qm qq
  have hr := count_mul w hq.1 hq.1 qq
  obtain ⟨s,_,rr⟩ := cd_mul w hr hr
  have sm := op_pair_dvd w hr hy ry ry rr yy
  have vb := op_unscale w hq.2.1 (count_mul w hq.1 hr qr) (op_reassociate w qq qr rr) qb
    (cd_add w sm sm mm)
  have cube := rpow_succ (rpow_succ (rpow_one w (cd_axis w hq.1)) two qq) three qr
  exact ⟨op_power_length_order w two hp hq oq pq pow power ke cube vb,dj⟩

/-- The same length is even and divisible by the specified square of five. -/
theorem op_five_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pq : CongruentCount Q e o q p e) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a h b) (base : DivisorRead Q e o m c u)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (om : ¬ CountDvd Q e o d m)
    (qa : am_mul Q e o q a u) (qb : am_mul Q e o q b z) (mm : IntrinsicSum Q m m z)
    (ke : IntrinsicSum Q k e j) (qq : am_mul Q e o q q r) :
    CountDvd Q e o r j ∧ CountDvd Q e o d j := by
  have hq := (op_five_prime w two three four five).1
  have hr := count_mul w hq hq qq
  obtain ⟨v,_,qr⟩ := cd_mul w hq hr
  obtain ⟨vj,dj⟩ := op_five_length_cube w two three four five hp odd pq pow power base
    hy yy om qa qb mm ke qq qr
  exact ⟨cd_trans w ⟨q,hq,aq_comm w qr (cd_axis w hr)⟩ vj,dj⟩

#print axioms op_five_length_cube
#print axioms op_five_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
