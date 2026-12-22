import AbcFirstLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d g m n q u v y : X}

/-- At the doubled modulus an odd number of steps has the same
    remainder as one step from the same starting row. -/
theorem abc_fan_split_odd (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : IntrinsicSum Q m m n) (hu : rc_count Q e o u)
    (hq : rc_count Q e o q) (odd : ¬ CountDvd Q e o d q)
    (mq : am_mul Q e o m q g) (ug : IntrinsicSum Q u g v)
    (um : IntrinsicSum Q u m a) : CongruentCount Q e o n a v := by
  obtain ⟨i,t,hi,ii,te⟩ := (abc_lift_parity w two hq).mp odd
  have md := aq_comm w ((ri_double w two).mpr mm) (cd_axis w hm)
  obtain ⟨r,_,mt⟩ := cd_mul w hm (count_add w hi hi ii)
  have ni := am_compose w md ((ri_double w two).mpr ii) mt
  have rm := ag_distrib w te mt (am_one_right w (cd_axis w hm)) mq
  have ra := az_rotate w rm (an_swap w um) (an_swap w ug)
  exact residue_add_multiple w (count_add w hu hm um) (count_add w hm hm mm)
    (abc_add_live w hm hm nm mm) hi ni (an_swap w ra)

/-- For an ordered gap divisible by m, divide its quotient by two. -/
theorem abc_fan_split_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : IntrinsicSum Q m m n) (hu : rc_count Q e o u)
    (um : IntrinsicSum Q u m a) (hg : rc_count Q e o g)
    (ug : IntrinsicSum Q u g y) (hit : CongruentCount Q e o m u y) :
    CongruentCount Q e o n u y ∨ CongruentCount Q e o n a y := by
  obtain ⟨q,hq,mq⟩ := residue_gap_dvd w hm hg ug hit
  rcases cd_decide w (rc_succ (count_one w) two) hq with ⟨i,hi,di⟩|odd
  · have md := aq_comm w ((ri_double w two).mpr mm) (cd_axis w hm)
    exact .inl (residue_add_multiple w hu (count_add w hm hm mm)
      (abc_add_live w hm hm nm mm) hi (am_compose w md di mq) ug)
  exact .inr (abc_fan_split_odd w two hm nm mm hu hq odd mq ug um)

/-- An odd displacement in units of m covers the other lift of the
    residue modulo 2m. The target can lie on either side of u. -/
theorem abc_fan_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : IntrinsicSum Q m m n) (hu : rc_count Q e o u)
    (hq : rc_count Q e o q) (odd : ¬ CountDvd Q e o d q)
    (mq : am_mul Q e o m q g) (ug : IntrinsicSum Q u g v)
    (hit : CongruentCount Q e o m u y) :
    CongruentCount Q e o n u y ∨ CongruentCount Q e o n v y := by
  have hn := count_add w hm hm mm
  have nn := abc_add_live w hm hm nm mm
  have hy := (residue_counts w hm hit).2
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,um⟩ := plus u m
  have va := residue_symm (abc_fan_split_odd w two hm nm mm hu hq odd mq ug um)
  rcases rc_distance w hu hy with ⟨h,hh,uh|yh⟩
  · rcases abc_fan_split_gap w two hm nm mm hu um hh uh hit with uy|ay
    · exact .inl uy
    exact .inr (residue_trans w hn va ay)
  obtain ⟨b,ym⟩ := plus y m
  rcases abc_fan_split_gap w two hm nm mm hy ym hh yh (residue_symm hit) with yu|bu
  · exact .inl (residue_symm yu)
  obtain ⟨c,bm⟩ := plus b m
  have ca := residue_add_right w hn nn bu hm bm um
  have yc := residue_add_multiple w hy hn nn (count_one w) (am_one_right w (cd_axis w hn))
    (az_rotate w ym mm bm)
  exact .inr (residue_trans w hn va (residue_symm (residue_trans w hn yc ca)))

#print axioms abc_fan_split_odd
#print axioms abc_fan_split_gap
#print axioms abc_fan_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
