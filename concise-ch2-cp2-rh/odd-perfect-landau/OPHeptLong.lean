import OPHeptLow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At length seven the multiplier cancels from the correction.
    Its remaining double is too small to agree with one at r. -/
theorem op_hept_long {S T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (rf : ¬ SameRow Q r T)
    (hq : CountPrime Q e o q) (low : Within Q e o T q)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q) (vv : am_mul Q e o T h v)
    (full : rpow_at Q e o q S y) (scan : DivisorRead Q e o y i b) (fr : am_mul Q e o T r b)
    (lu : am_mul Q e o S v u) (uu : IntrinsicSum Q u u a)
    (eq : CongruentCount Q e o r T a) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hs := count_add w ht ht six
  have hf := op_seven_prime w two three four seven
  obtain ⟨m,hm,sh⟩ := cd_mul w hs hh
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have zr := op_hept_low w two three four six seven hr hq low full scan fr hh he sh mm
  obtain ⟨k,_,st⟩ := cd_mul w hs hf.1
  have tm := az_exchange w st (aq_comm w st (cd_axis w hf.1)) vv sh lu
  have hz := count_add w hm hm mm
  obtain ⟨n,_,tn⟩ := cd_mul w hf.1 hz
  have fz := am_move w tn am_refl am_refl ((an_group w).single (ag_distrib w mm tm tm tn) uu)
  have re := op_residue_cancel w hr hf.1 (op_distinct_free w hf hr (fun h => rf (am_rev h)))
    one hz (am_one_right w (cd_axis w hf.1)) fz eq
  obtain ⟨i',hi,ie⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have er : Smaller Q e o e r :=
    ⟨i',hi,fun io => hr.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie))),an_swap w ie⟩
  have ez := residue_small_eq w hr.1 one hz er zr re
  have de := (factor_one w hd hm (am_move w ((ri_double w two).mpr mm) am_refl am_refl (am_rev ez))).1
  exact am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de)

#print axioms op_hept_long
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
