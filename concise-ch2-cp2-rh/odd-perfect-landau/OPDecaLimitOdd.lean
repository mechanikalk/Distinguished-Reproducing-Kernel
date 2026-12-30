import OPDecaTen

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

/-- An odd composite above nine reaches fifteen. A factor of
    three would require five copies. Otherwise every prime factor
    reaches both of the bounds three and five. -/
theorem op_deca_limit_odd {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (five : IntrinsicSum Q t d F) (tt : am_mul Q e o t t N)
    (tf : am_mul Q e o t F y) (hv : rc_count Q e o v)
    (high : Smaller Q e o N v) (odd : ¬ CountDvd Q e o d v)
    (miss : ¬ CountPrime Q e o v) : Within Q e o y v := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hF := count_add w ht.1 hd five
  have tn := divisor_within w ht.1 (aq_live w tt ht.2.1 ht.2.1) ⟨t,ht.1,tt⟩
  have tv := op_limit_strict w ht.1 hv tn high
  rcases cd_decide w ht.1 hv with hit|free
  · refine (op_mixed_multiple w two three five ht.1 odd hit
      (aq_comm w tf (cd_axis w hF))).resolve_right ?_
    intro small
    rcases small with vt|⟨b,tb,vb⟩
    · exact read_no_back w tv ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr vt⟩
    have vn := am_trans vb (am_congr w tb tt am_refl am_refl)
    exact read_no_back w high ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr vn⟩
  have nv : ¬ SameRow Q v o := fun vo => odd (cd_zero w hd vo)
  have ne : ¬ SameRow Q v e := fun ve => read_no_back w tv
    ⟨d,hd,(ag_rows w ve am_refl am_refl).mpr (an_swap w three)⟩
  refine (op_bound w (count_mul w ht.1 hF tf) hv).resolve_right ?_
  intro vy
  apply miss
  refine op_low_prime w hv nv ne ht.1 tf vy ?_
  intro q hq qv
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qv)
  obtain ⟨tq,step⟩ := op_odd_prime_gap w two three five hq oq
  exact ⟨tq,step.resolve_left fun qt => free (cd_move w qv qt am_refl)⟩

#print axioms op_deca_limit_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
