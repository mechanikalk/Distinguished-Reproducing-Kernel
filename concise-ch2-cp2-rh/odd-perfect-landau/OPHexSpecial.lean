import OPHexFive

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

/-- The odd return of the exceptional block forces the
    block to be five, with reading exactly six. -/
theorem op_hex_special {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (six : IntrinsicSum Q t t S) (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (ps : ¬ CountDvd Q e o p S)
    (sa : am_mul Q e o S a u) (hs : CountPrime Q e o s)
    (fs : Within Q e o F s) (oj : ¬ CountDvd Q e o d j)
    (full : rpow_at Q e o s j y) (power : DivisorRead Q e o y h b)
    (bu : CountDvd Q e o b u) (back : OPFreePeriod Q e o d p y) :
    SameRow Q s F ∧ SameRow Q j e ∧ SameRow Q y F ∧ SameRow Q b S := by
  have one := count_one w
  have ht := rc_succ pd.1 three
  have hF := rc_succ (rc_succ ht four) five
  have hS := count_add w ht ht six
  have fe := bezout_translate w three (az_rotate w four two five) six
  have ed : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  obtain ⟨i,m,hi,di,me⟩ := (count_class_quotient w pd.1 pd.2.1 one ed).mp
    (op_odd w two (rpow_count full) oj)
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hs.1) hi
  obtain ⟨z,_,sx⟩ := cd_mul w hs.1 (op_period_power_count w hs.1 short)
  obtain ⟨n,il⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨g,ze⟩ := (an_group w).reversible.toProbeSum.total z e
  have ij := az_rotate w ((ri_double w two).mp di) il me
  have gs := op_hex_half w two pd hp odd pow hS ps sa hs oj full power bu back short il ij sx ze
  obtain ⟨sf,je⟩ := op_hex_five w hF fe hs fs short il ij sx ze gs
  have ys := rpow_congr w full (rpow_one w (cd_axis w hs.1)) am_refl je
  obtain ⟨c,v,prime,_⟩ := divisor_read_exists w hs.1 hs.2.1
  have bv := (divisor_read_unique w power prime ys).2
  have ve := (divisor_prime w hs prime).2
  exact ⟨sf,je,am_trans ys sf,am_trans bv ((an_group w).single
    ((ag_rows w sf am_refl am_refl).mp ve) fe)⟩

#print axioms op_hex_special
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
