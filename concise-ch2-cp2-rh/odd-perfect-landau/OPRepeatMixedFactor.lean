import OPMixedFree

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

/-- For ym congruent to v, free periods of m and v give one of y.
    Multiply by the preceding power in the return of v. -/
theorem op_repeat_mixed_factor (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hh : CountPrime Q e o h)
    (hy : rc_count Q e o y) (hm : rc_count Q e o m)
    (ym : am_mul Q e o y m x) (xv : CongruentCount Q e o r x v)
    (right : OPFreePeriod Q e o h r v) (back : OPFreePeriod Q e o h r m) :
    OPFreePeriod Q e o h r y := by
  obtain ⟨k,b,hk,vk,be⟩ := right
  have hv := (residue_counts w hr.1 xv).2
  obtain ⟨j,hj,je⟩ := (rc_cases (rpow_count vk)).resolve_left
    (fun ko => hk (cd_zero w hh.1 ko))
  obtain ⟨a,_,vj,_⟩ := rpow_total w (cd_axis w hv) hj
  have ha := op_period_power_count w hv vj
  obtain ⟨s,ak,se⟩ := op_period_swap w hr.1 hr.2.1 vj vk be
  obtain ⟨n,_,ma⟩ := cd_mul w hm ha
  obtain ⟨l,_,xa⟩ := cd_mul w (count_mul w hy hm ym) ha
  have lb := residue_mul_right w hr.1 hr.2.1 xv ha xa ((rpow_step w vj je).mp vk)
  exact op_length_complement w hr hy (op_reassociate w ym ma xa)
    (residue_trans w hr.1 lb be) (op_period_pair w hh hr.1 hr.2.1 ma back ⟨k,s,hk,ak,se⟩)

/-- A prime in the endpoint either occurs at the requested multiplicity
    or returns at a length missing the requested prime. -/
theorem op_repeat_mixed_base (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (ht : CountPrime Q e o t) (tx : CountDvd Q e o t x)
    (je : IntrinsicSum Q j e h) (hh : CountPrime Q e o h) :
    CountMultiplicity Q e o t x j ∨ OPFreePeriod Q e o h r t := by
  obtain ⟨i,y,m,f',b,l,u,ti,full,_,_,power,base,_,bu⟩ := op_split_read w ht read
  have hu := (count_read_counts w base.2).2.2
  have hy := (count_read_counts w power.2).1
  have ba := cd_trans w (show CountDvd Q e o b s from ⟨u,hu,bu⟩) sa
  have ni := (multiplicity_support w ht ti).mp tx
  obtain ⟨v,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  have hv := op_pure_length w two hr rd pow ht full power ni ba ie
  rcases cd_decide w hh.1 hv.1 with ⟨g,hg,hg'⟩|miss
  · have ge := (hv.2.2.2 h g hh.1 hg hg').resolve_left hh.2.2.1
    have vh := am_congr w hg' (am_one_right w (cd_axis w hh.1)) am_refl ge
    exact .inl (tally_move w ti am_refl (rc_injective w ie je vh))
  obtain ⟨z,_,ty⟩ := cd_mul w ht.1 hy
  have rb := op_donor_power_hit w hr pow ht full power ni ba
  exact .inr ⟨v,z,miss,rpow_succ full ie ty,(op_power_hit w ht hr full power ty ie).1.mpr (.inr rb)⟩

#print axioms op_repeat_mixed_factor
#print axioms op_repeat_mixed_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
