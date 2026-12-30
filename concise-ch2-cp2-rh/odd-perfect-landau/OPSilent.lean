import OPStripFactor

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

/-- A positive count whose prime divisors all miss the unit column. -/
def OPSilent (Q : X → X → Prop) (e o a : X) : Prop :=
  rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
    ∀ p, CountPrime Q e o p → CountDvd Q e o p a → ¬ TurnRoot Q e o p

theorem op_silent_unit (w : rw_marked Q e o f M D P) : OPSilent Q e o e := by
  refine ⟨count_one w,am_one_live w,?_⟩
  rintro p hp ⟨x,hx,px⟩ _
  exact hp.2.2.1 (factor_one w hp.1 hx px).1

theorem op_silent_prime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (miss : ¬ TurnRoot Q e o p) : OPSilent Q e o p := by
  refine ⟨hp.1,hp.2.1,?_⟩
  rintro q hq ⟨x,hx,qx⟩ ⟨y,a,b,hy,yy,ae,qb⟩
  have xe := (hp.2.2.2 q x hq.1 hx qx).resolve_left hq.2.2.1
  have pq := am_congr w qx (am_one_right w (cd_axis w hq.1)) am_refl xe
  exact miss ⟨y,a,b,hy,yy,ae,cd_move w qb (am_rev pq) am_refl⟩

theorem op_silent_mul (w : rw_marked Q e o f M D P)
    (ha : OPSilent Q e o a) (hb : OPSilent Q e o b)
    (ab : am_mul Q e o a b c) : OPSilent Q e o c := by
  refine ⟨count_mul w ha.1 hb.1 ab,aq_live w ab ha.2.1 hb.2.1,?_⟩
  intro p hp pc
  exact (count_euclid w hp ha.1 hb.1 ab pc).elim (ha.2.2 p hp) (hb.2.2 p hp)

theorem op_silent_div (w : rw_marked Q e o f M D P)
    (hc : OPSilent Q e o c) (ha : rc_count Q e o a)
    (ac : CountDvd Q e o a c) : OPSilent Q e o a := by
  obtain ⟨b,_,ab⟩ := id ac
  exact ⟨ha,fun ao => hc.2.1 ((am_zero w ab).mpr (.inl ao)),
    fun p hp pa => hc.2.2 p hp (cd_trans w pa ac)⟩

/-- The unit input gives a root at two. -/
theorem op_silent_odd (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (ha : OPSilent Q e o a) : ¬ CountDvd Q e o d a := by
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  exact fun da => ha.2.2 d pd da ⟨e,e,d,count_one w,am_one_left,two,cd_self w hd⟩

#print axioms OPSilent
#print axioms op_silent_unit
#print axioms op_silent_prime
#print axioms op_silent_mul
#print axioms op_silent_div
#print axioms op_silent_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
