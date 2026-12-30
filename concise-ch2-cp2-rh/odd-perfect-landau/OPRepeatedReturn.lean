import OPRootExhaust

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

/-- If a larger prime repeats the exponent and its sum also
    contains r, the prime cannot be below r. Otherwise it
    misses every earlier power of q but returns at the same length. -/
theorem op_repeated_return (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (hz : CountPrime Q e o z) (hr : CountPrime Q e o r)
    (first : rpow_at Q e o q j x) (left : DivisorRead Q e o x h u)
    (ur : SameRow Q u r) (second : rpow_at Q e o z j y)
    (right : DivisorRead Q e o y i b) (rb : CountDvd Q e o r b)
    (qz : Smaller Q e o q z) : Within Q e o r z ∧ ¬ CongruentCount Q e o z r e := by
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have lr : Smaller Q e o l r := ⟨e,count_one w,am_one_live w,le⟩
  have rz : Within Q e o r z := by
    apply (op_bound w hr.1 hz.1).resolve_right
    intro zr
    obtain ⟨s,je⟩ := (an_group w).reversible.toProbeSum.total j e
    have sl := op_exact_order w hq first left hr ur je hl le
    have rs : ¬ CountDvd Q e o r s := fun h =>
      read_no_back w lr (divisor_within w hr.1 nl (cd_trans w h sl))
    have miss : ¬ CountDvd Q e o r z := fun h => read_no_back w zr (divisor_within w hr.1 hz.2.1 h)
    obtain ⟨g,_,qx⟩ := cd_mul w hq.1 (op_period_power_count w hq.1 first)
    obtain ⟨a,_,zy⟩ := cd_mul w hz.1 (op_period_power_count w hz.1 second)
    have ru := cd_move w (cd_self w hr.1) am_refl (am_rev ur)
    have ge := (op_power_hit w hq hr first left qx je).1.mpr (.inr ru)
    have ae := (op_power_hit w hz hr second right zy je).1.mpr (.inr rb)
    exact op_root_exhaust w hr hq.1 hz.1 rs miss (rpow_succ first je qx) ge
      (fun _ _ => op_root_band_unit w hq first left hr ur je)
      (fun _ _ => op_root_band w hq first left hr ur je hz qz zr)
      (rpow_succ second je zy) ae
  refine ⟨rz,?_⟩
  intro re
  have zl := residue_gap_dvd w hz.1 hl (an_swap w le) (residue_symm re)
  exact read_no_back w lr (within_trans w rz (divisor_within w hz.1 nl zl))

#print axioms op_repeated_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
