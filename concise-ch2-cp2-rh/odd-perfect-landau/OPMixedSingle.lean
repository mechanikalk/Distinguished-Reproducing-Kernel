import OPThirdLarge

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

/-- Removing one copy from the exact block 3² leaves
    a correction of four after doubling, instead of three. -/
theorem op_mixed_single (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (tt : am_mul Q e o t t y) (read : DivisorRead Q e o y h b) (br : SameRow Q b r)
    (hm : rc_count Q e o m) (tm : am_mul Q e o t m x) :
    ¬ OPFreePeriod Q e o r p m := by
  intro period
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hy := count_mul w ht.1 ht.1 tt
  have square := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  obtain ⟨u,_,rd⟩ := cd_mul w hr.1 hd
  obtain ⟨n,hn,ty⟩ := cd_mul w ht.1 hy
  have db := am_move w (aq_comm w rd (cd_axis w hd)) am_refl (am_rev br) am_refl
  have eu := an_swap w (op_geometric w ht square read three ty db)
  have ne := residue_symm (residue_add_multiple w one hr.1 hr.2.1 hd rd eu)
  obtain ⟨v,hv,rv⟩ := id rg
  have xe := residue_symm (residue_add_multiple w one hr.1 hr.2.1 hv rv eg)
  obtain ⟨c,_,xt,_⟩ := rpow_total w (cd_axis w (count_add w one hg eg)) ht.1
  have ac := op_free_equal w hr rr hm tm xt (rpow_succ square three ty)
    (op_period_raise w hr.1 hr.2.1 xe xt) ne period
  obtain ⟨l,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have eq := op_linear_compare w hr rr hg rg eg hs se rs gg hd rd eu xt
    (rpow_one w (cd_axis w hn)) am_one_left dd ac
  have te := (rc_add_step w two three).mp dd
  obtain ⟨i,hi,ri⟩ := residue_gap_dvd w hr.1 one te eq
  exact hr.2.2.1 (factor_one w hr.1 hi ri).1

#print axioms op_mixed_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
