import OPHistoryWindow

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

/-- A power returning to the unit modulo a positive count returns
    again at each multiple of its exponent. -/
theorem op_multiple_return (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (pl : rpow_at Q e o p l x) (pm : rpow_at Q e o p m y)
    (div : CountDvd Q e o l m) (xe : CongruentCount Q e o d x e) :
    CongruentCount Q e o d y e := by
  obtain ⟨n,hn,ln⟩ := div
  have hl := rpow_count pl
  refine rc_induct hn (fun a => ∀ b c, am_mul Q e o l a b → rpow_at Q e o p b c →
    CongruentCount Q e o d c e) ?_ ?_ m y ln pm
  · intro a ao b c la pc
    have bo := (am_zero w la).mpr (.inr ao)
    have ce := rpow_congr w pc (rpow_zero (cd_axis w hp)) am_refl bo
    exact residue_symm (residue_of_row w hd nd (count_one w) (am_rev ce))
  intro a b ha ih ab j z lb pz
  obtain ⟨k,hk,la⟩ := cd_mul w hl ha
  have kl := ag_distrib w ab la (am_one_right w (cd_axis w hl)) lb
  obtain ⟨v,_,pv,_⟩ := rpow_total w (cd_axis w hp) hk
  exact residue_mul w hd nd (ih k v la pv) xe ((rpow_add_iff w pv pl kl).mp pz) am_one_left

/-- If the shorter chain length divides the longer, its divisor sum
    divides the longer sum. Compare the two powers modulo the shorter
    sum times the predecessor of p, then cancel that predecessor. -/
theorem op_length_dvd (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (shortPow : rpow_at Q e o p i a) (shortRead : DivisorRead Q e o a h u)
    (longPow : rpow_at Q e o p k b) (longRead : DivisorRead Q e o b j v)
    (stepI : IntrinsicSum Q i e l) (stepK : IntrinsicSum Q k e m)
    (div : CountDvd Q e o l m) : CountDvd Q e o u v := by
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nr : ¬ SameRow Q r o := fun ro =>
    hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  obtain ⟨ha,_,hu⟩ := count_read_counts w shortRead.2
  obtain ⟨hb,_,hv⟩ := count_read_counts w longRead.2
  obtain ⟨x,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨y,_,pb⟩ := cd_mul w hp.1 hb
  obtain ⟨d,hd,ru⟩ := cd_mul w hr hu
  obtain ⟨t,ht,rv⟩ := cd_mul w hr hv
  have de := op_geometric w hp shortPow shortRead re pa ru
  have te := op_geometric w hp longPow longRead re pb rv
  have nd : ¬ SameRow Q d o := by
    intro do'
    have xe := am_rev ((rc_add_zero w do').mp (an_swap w de))
    exact hp.2.2.1 (factor_one w hp.1 ha (am_move w pa am_refl am_refl xe)).1
  have ex := residue_add_multiple w (count_one w) hd nd (count_one w)
    (am_one_right w (cd_axis w hd)) (an_swap w de)
  have ye := op_multiple_return w hp.1 hd nd (rpow_succ shortPow stepI pa)
    (rpow_succ longPow stepK pb) div (residue_symm ex)
  exact op_unscale w nr hu ru rv (residue_gap_dvd w hd ht (an_swap w te) (residue_symm ye))

#print axioms op_multiple_return
#print axioms op_length_dvd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
