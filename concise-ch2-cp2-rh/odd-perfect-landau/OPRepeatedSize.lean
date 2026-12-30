import OPRepeatedPower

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

/-- The sum at a positive power strictly exceeds that power. At the
    same exponent it fits below the power of any larger count. -/
theorem op_repeated_scan (w : rw_marked Q e o f M D P)
    (hz : CountPrime Q e o z) (full : rpow_at Q e o z j y)
    (read : DivisorRead Q e o y i b) :
    ((¬ SameRow Q j o) → Smaller Q e o y b) ∧
    ∀ t p, rc_count Q e o t → Smaller Q e o z t → rpow_at Q e o t j p → Within Q e o b p := by
  have unit := (readings_unit w).1
  have free : ¬ CountDvd Q e o z e := by
    rintro ⟨v,hv,zv⟩
    exact hz.2.2.1 (factor_one w hz.1 hv zv).1
  refine rpow_induct full (fun k x => ∀ c s, DivisorRead Q e o x c s →
    ((¬ SameRow Q k o) → Smaller Q e o x s) ∧
    ∀ t p, rc_count Q e o t → Smaller Q e o z t → rpow_at Q e o t k p → Within Q e o s p)
    ?_ ?_ i b read
  · intro k x ko xe c s scan
    refine ⟨fun nk => (nk ko).elim,?_⟩
    intro t p ht _ tp
    have se := (divisor_read_unique w scan unit xe).2
    have pe := (rpow_zero_iff w (cd_axis w ht) ko).mp tp
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans se (am_rev pe))⟩
  intro k l x y zk ih kl zy c s scan
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hz zk z).1 am_refl)
  obtain ⟨h,u,prev,_,hu,_⟩ := divisor_read_exists w hx nx
  obtain ⟨r,zu,re⟩ := op_recurrence w hz (rpow_succ zk kl zy) free
    (am_one_right w (cd_axis w (count_read_counts w scan.2).1)) zy unit prev scan
  refine ⟨fun _ => pairing_below w re (op_within_mul w hz.1 (op_sum_bound w prev) zy zu),?_⟩
  intro t p ht zt tp
  obtain ⟨v,_,tk,_⟩ := rpow_total w (cd_axis w ht) (rpow_count zk)
  obtain ⟨m,_,tu⟩ := cd_mul w ht hu
  have nu := (divisor_prefix_live w hx prev.2 nx).2
  obtain ⟨g,hg,ng,rg⟩ := op_growth_three_scale w hu nu zt
    (aq_comm w zu (cd_axis w hu)) (aq_comm w tu (cd_axis w hu))
  obtain ⟨d,hd,de⟩ := (rc_cases hg).resolve_left ng
  have sm : Within Q e o s m := ⟨d,hd,bezout_translate w (an_swap w de) re rg⟩
  exact within_trans w sm (op_within_mul w ht ((ih h u prev).2 t v ht zt tk) tu
    ((rpow_step w tk kl).mp tp))

/-- At a repeated exponent, a reading equal to the a-th power of
    the first reading requires a base at least the a-th power
    of the first base. -/
theorem op_repeated_size (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (hz : CountPrime Q e o z) (hr : CountPrime Q e o r)
    (first : rpow_at Q e o q j x) (left : DivisorRead Q e o x h u)
    (ur : SameRow Q u r) (second : rpow_at Q e o z j y)
    (right : DivisorRead Q e o y i b) (ra : rpow_at Q e o r a b)
    (qa : rpow_at Q e o q a t) : Within Q e o t z := by
  have ht := op_period_power_count w hq.1 qa
  rcases hs_row_cases w a o with ao|na
  · have te := (rpow_zero_iff w (cd_axis w hq.1) ao).mp qa
    obtain ⟨d,hd,de⟩ := (rc_cases hz.1).resolve_left hz.2.1
    exact ⟨d,hd,(ag_rows w te am_refl am_refl).mpr (an_swap w de)⟩
  have nj : ¬ SameRow Q j o := by
    intro jo
    have xe := (rpow_zero_iff w (cd_axis w hq.1) jo).mp first
    exact hr.2.2.1 (am_trans (am_rev ur) (divisor_read_unique w left (readings_unit w).1 xe).2)
  obtain ⟨g,hg,ng,xg⟩ := (op_repeated_scan w hq first left).1 nj
  have xr : Smaller Q e o x r := ⟨g,hg,ng,(ag_rows w am_refl am_refl ur).mp xg⟩
  have hx := (count_read_counts w left.2).1
  obtain ⟨p,_,xa,_⟩ := rpow_total w (cd_axis w hx) (rpow_count ra)
  obtain ⟨m,_,tj,_⟩ := rpow_total w (cd_axis w ht) (rpow_count first)
  obtain ⟨s,_,ja⟩ := cd_mul w (rpow_count first) (rpow_count ra)
  have pm := rpow_congr w (op_iterated_power w first xa ja)
    (op_iterated_power w qa tj (aq_comm w ja (cd_axis w (rpow_count ra)))) am_refl am_refl
  have xm := rpow_move w xa am_refl am_refl pm
  have mb := (op_repeated_grow w hx hr xr xm ra).2 na
  exact (op_bound w ht hz.1).resolve_right (fun zt =>
    read_no_back w mb ((op_repeated_scan w hz second right).2 t m ht zt tj))

#print axioms op_repeated_scan
#print axioms op_repeated_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
