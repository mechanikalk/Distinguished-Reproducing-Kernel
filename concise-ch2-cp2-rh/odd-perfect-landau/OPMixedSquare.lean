import OPCarryCycle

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

/-- The full power supplying three has exponent two. Keep both
    scans and the absence of its prime from the complementary factor. -/
theorem op_mixed_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r) (ne : ¬ SameRow Q r t)
    (pow : rpow_at Q e o r k a) (ta : am_mul Q e o t a u)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m) :
    ∃ q y v z c s g, CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧
      (¬ SameRow Q q t) ∧ am_mul Q e o q q y ∧ am_mul Q e o y v m ∧
      (¬ CountDvd Q e o q v) ∧ DivisorRead Q e o v c s ∧ DivisorRead Q e o y g z ∧
      CountDvd Q e o t z ∧ am_mul Q e o z s u := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := count_prime_three w two three
  have te := residue_symm (residue_add_multiple w one hd nd one
    (am_one_right w (cd_axis w hd)) (an_swap w three))
  have ae := op_period_raise w hd nd (op_odd w two hr.1 odd) pow
  have ou : ¬ CountDvd Q e o d u := by
    intro du
    obtain ⟨v,hv,dv⟩ := residue_dvd_transport w hd (residue_mul w hd nd te ae ta am_one_left) du
    exact am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero
      (ra_origin w) e).1 (factor_one w hd hv dv).1)
  have ha := op_period_power_count w hr.1 pow
  obtain ⟨q,i,b,n,x,hq,qm,qt,ti,qi,scan,tx⟩ := op_donor w base ht ⟨a,ha,ta⟩
  have oq : ¬ CountDvd Q e o d q := fun dq => om (cd_trans w dq qm)
  obtain ⟨l,y,v,g,z,c,s,tl,ql,yv,free,power,rest,_,zs⟩ := op_split_read w hq base
  have same := rpow_congr w qi ql am_refl (tally_unique w (hit_weight w q) ti tl)
  have tz := cd_move w tx am_refl (divisor_read_unique w scan power same).2
  have dl := (cd_decide w hd (rpow_count ql)).resolve_right
    (fun miss => ou (op_supplies w two base om hq tl miss))
  have ld := op_donor_three_dvd w two three hr odd ne hq ql power dl pow ta tz
    ⟨s,(count_read_counts w rest.2).2.2,zs⟩
  have qq := (rpow_step w (rpow_one w (cd_axis w hq.1))
    ((ag_rows w am_refl am_refl (am_rev ld)).mp two)).mp ql
  exact ⟨q,y,v,z,c,s,g,hq,oq,qt,qq,yv,free,rest,power,tz,zs⟩

#print axioms op_mixed_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
