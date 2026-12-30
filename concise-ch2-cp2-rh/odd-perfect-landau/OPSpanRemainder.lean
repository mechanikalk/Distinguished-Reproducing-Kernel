import OPSpanOther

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

/-- Strip S² from the bound at SL, then peel two twice. -/
theorem op_span_remainder {S J L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S)
    (ss : am_mul Q e o S S r) (hJ : rc_count Q e o J)
    (jj : IntrinsicSum Q J J L) (sq : am_mul Q e o J J t)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (ke : IntrinsicSum Q k e L)
    (sb : am_mul Q e o S b z) (hit : CountDvd Q e o S b)
    (base : DivisorRead Q e o v c s) (vz : CountDvd Q e o v z)
    (va : CountDvd Q e o s a) (ov : ¬ CountDvd Q e o d v)
    (sv : CountDvd Q e o S v) (hy : rc_count Q e o y) (yy : am_mul Q e o y y v) :
    ∃ u, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ am_mul Q e o r u v ∧ CountDvd Q e o u t := by
  have hL := count_add w hJ hJ jj
  obtain ⟨i,hi,sl⟩ := cd_mul w hS.1 hL
  obtain ⟨q,x,pi,ex,zx⟩ := op_sept_repeat w hS hp pow first sb hit ke sl
  obtain ⟨g,_,ii⟩ := cd_mul w hi hi
  have vg := op_stair_square w two hp pow base va ov hy yy pi ex (cd_trans w vz zx) ii
  have sy := (count_euclid w hS hy hy yy sv).elim id id
  obtain ⟨u,hu,ru⟩ := op_pair_dvd w hS.1 hy sy sy ss yy
  have nu : ¬ SameRow Q u o := fun uo => base.1 ((am_zero w ru).mpr (.inr uo))
  have ou : ¬ CountDvd Q e o d u := fun du => ov
    (cd_trans w du ⟨r,count_mul w hS.1 hS.1 ss,aq_comm w ru (cd_axis w hu)⟩)
  obtain ⟨m,_,ll⟩ := cd_mul w hL hL
  have rm := aq_quad w sl sl ss ll ii
  have um := op_unscale w (aq_live w ss hS.2.1 hS.2.1) hu ru rm vg
  obtain ⟨n,hn,lj⟩ := cd_mul w hL hJ
  have un := op_span_half w two hu hn ou um (ag_distrib w jj lj lj ll)
  exact ⟨u,hu,nu,ru,op_span_half w two hu (count_mul w hJ hJ sq) ou un
    (ad_right w (an_group w) jj sq sq lj)⟩

#print axioms op_span_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
