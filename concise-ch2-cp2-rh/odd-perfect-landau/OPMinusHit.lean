import OPNext

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If the successor of p is a multiple of the odd prime q, the sum
    at a power of p is a multiple of q exactly for an even chain length. -/
theorem op_minus_hit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (pe : IntrinsicSum Q p e u) (qu : CountDvd Q e o q u)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) : CountDvd Q e o q b ↔ CountDvd Q e o d j := by
  obtain ⟨z,_,pa⟩ := cd_mul w hp.1 (count_read_counts w power.2).1
  have test := (op_power_hit w hp hq pow power pa ke).1
  have pj := rpow_succ pow ke pa
  constructor
  · intro qb
    exact op_negate_power w two hq odd hp.1 pe qu pj (test.mpr (.inr qb))
  rintro ⟨t,ht,dt⟩
  obtain ⟨x,_,pp⟩ := cd_mul w hp.1 hp.1
  have xe := op_negate_mul w hq hp.1 hp.1 pe pe qu qu pp
  have tt := ad_right w (an_group w) two am_one_left am_one_left dt
  obtain ⟨y,_,pt,_⟩ := rpow_total w (cd_axis w hp.1) ht
  have xt := (rpow_product w pp pt pt).mpr ((rpow_add_iff w pt pt tt).mp pj)
  apply (test.mp (op_unit_power w hq xe xt)).resolve_left
  intro same
  have ud := residue_add_right w hq.1 hq.2.1 same (count_one w) pe two
  obtain ⟨r,hr,qr⟩ := residue_dvd_transport w hq.1 ud qu
  have re := (factor_two w hq.1 hr two qr).resolve_left hq.2.2.1
  have dq := am_congr w qr (am_one_right w (cd_axis w hq.1)) am_refl re
  exact odd (cd_move w (cd_self w (rc_succ (count_one w) two)) am_refl dq)

/-- At an odd perfect endpoint, a shared odd prime of p+1 and the
    full power sum singles out p as the unique prime of odd multiplicity. -/
theorem op_minus_special (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (pe : IntrinsicSum Q p e u) (qu : CountDvd Q e o q u)
    (tk : CountMultiplicity Q e o p n k) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a h b) (qb : CountDvd Q e o q b) :
    CountDvd Q e o d b ∧ (¬ CountDvd Q e o d k) ∧
    ∀ r i, CountPrime Q e o r → CountMultiplicity Q e o r n i →
      ((¬ CountDvd Q e o d i) ↔ SameRow Q r p) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ke⟩ := plus k e
  have dj := (op_minus_hit w two hp hq oq pe qu pow power ke).mp qb
  have hd := rc_succ (count_one w) two
  have ok : ¬ CountDvd Q e o d k := by
    intro dk
    obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) dk dj ke
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hv dv).1)
  have pn := (multiplicity_support w hp tk).mpr (fun ko => ok (cd_zero w hd ko))
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  refine ⟨(op_power_parity w two hp op' pow power).mpr ok,ok,?_⟩
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨z,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,only⟩ :=
    op_special w two three four read odd perfect
  have pz := (only p k hp tk).mp ok
  intro r i hr ti
  exact ⟨fun oi => am_trans ((only r i hr ti).mp oi) (am_rev pz),
    fun rp => (only r i hr ti).mpr (am_trans rp pz)⟩

#print axioms op_minus_hit
#print axioms op_minus_special
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
