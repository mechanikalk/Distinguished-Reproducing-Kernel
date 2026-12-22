import OPMixedSplit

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

/-- A return at an exponent missed by r passes to a quotient
    when the whole and the removed factor both have such returns. -/
theorem op_mixed_free_div (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hy : rc_count Q e o y) (xy : am_mul Q e o x y z)
    (left : OPFreePeriod Q e o r p x) (whole : OPFreePeriod Q e o r p z) :
    OPFreePeriod Q e o r p y := by
  obtain ⟨j,a,rj,xj,ae⟩ := left
  obtain ⟨k,b,rk,zk,be⟩ := whole
  have hj := rpow_count xj
  have hk := rpow_count zk
  obtain ⟨t,ht,jk⟩ := cd_mul w hj hk
  have rt : ¬ CountDvd Q e o r t := fun hit => (count_euclid w hr hj hk jk hit).elim rj rk
  obtain ⟨c,_,ak,_⟩ := rpow_total w (rpow_axis w xj) hk
  obtain ⟨g,_,bj,_⟩ := rpow_total w (rpow_axis w zk) hj
  obtain ⟨h,_,yt,_⟩ := rpow_total w (cd_axis w hy) ht
  have xt := op_iterated_power w xj ak jk
  have zt := op_iterated_power w zk bj (aq_comm w jk (cd_axis w hk))
  have ch := (rpow_product w xy xt yt).mp zt
  have gh := residue_mul w hp np (op_period_raise w hp np ae ak)
    (residue_refl w (op_period_power_count w hy yt) hp np) ch am_one_left
  exact ⟨t,h,rt,yt,residue_trans w hp (residue_symm gh) (op_period_raise w hp np be bj)⟩

/-- Divisibility of a full sum by r² makes its base return
    after the length of that sum. -/
theorem op_mixed_free_base (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (scan : DivisorRead Q e o y h b) (pb : CountDvd Q e o p b)
    (jn : IntrinsicSum Q j e n) (rn : ¬ CountDvd Q e o r n) :
    OPFreePeriod Q e o r p q := by
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  have hp := count_mul w hr.1 hr.1 rr
  have np := aq_live w rr hr.2.1 hr.2.1
  obtain ⟨l,hl,le⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨z,_,qy⟩ := cd_mul w hq.1 hy
  obtain ⟨u,_,lb⟩ := cd_mul w hl hb
  obtain ⟨v,hv,pv⟩ := cd_trans w pb ⟨l,hl,aq_comm w lb (cd_axis w hb)⟩
  have ze := residue_symm (residue_add_multiple w (count_one w) hp np hv pv
    (an_swap w (op_geometric w hq full scan le qy lb)))
  exact ⟨n,z,rn,rpow_succ full jn qy,ze⟩

#print axioms op_mixed_free_div
#print axioms op_mixed_free_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
