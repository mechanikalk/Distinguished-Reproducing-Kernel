import OPReturnExact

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

/-- When σ(p^k) = s y² and p divides s+1, the same y supplies a
    turn at p. Both (s+1)y² and σ(p^k)-1 are multiples of p. -/
theorem op_double_turn (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (pa : CountDvd Q e o p a) (power : DivisorRead Q e o a h m)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y r)
    (hs : rc_count Q e o s) (sr : am_mul Q e o s r m) (se : IntrinsicSum Q s e g)
    (pg : CountDvd Q e o p g) : TurnRoot Q e o p := by
  have law := an_group w
  have ha := (count_read_counts w power.2).1
  have hr := count_mul w hy hy yy
  obtain ⟨q,hq,pq⟩ := pa
  have nq : ¬ SameRow Q q o := fun qo => power.1 ((am_zero w pq).mpr (.inr qo))
  obtain ⟨j,u,prev,_,hu,_⟩ := divisor_read_exists w hq nq
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  obtain ⟨i,pu,ie⟩ := op_recurrence w hp pow free
    (am_one_right w (cd_axis w ha)) pq (readings_unit w).1 prev power
  obtain ⟨v,_,gr⟩ := cd_mul w (count_add w hs (count_one w) se) hr
  have mr := ad_right w law se sr am_one_left gr
  obtain ⟨z,re⟩ := law.reversible.toProbeSum.total r e
  have iz := az_rotate w ie (an_swap w re) mr
  exact ⟨y,r,z,hy,yy,re,cd_diff w hp.1 (rc_succ hr re) ⟨u,hu,pu⟩
    (cd_trans w pg ⟨r,hr,gr⟩) iz⟩

#print axioms op_double_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
