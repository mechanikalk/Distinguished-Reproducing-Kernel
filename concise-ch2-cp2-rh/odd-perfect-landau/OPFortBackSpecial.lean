import OPFortBackFactor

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

/-- The odd return places s^(i+1)+1 in fourteen, where
    j = 2i+1. This factor is fourteen itself and i vanishes.
    Thus the exceptional block is its prime and reads fourteen. -/
theorem op_fort_back_special {F S D' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (fourteen : IntrinsicSum Q S S D')
    (pd : CountPrime Q e o d) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (ps : ¬ CountDvd Q e o p D')
    (sa : am_mul Q e o D' a u) (hs : CountPrime Q e o s)
    (sl : CongruentCount Q e o l s e) (oj : ¬ CountDvd Q e o d j)
    (full : rpow_at Q e o s j y) (power : DivisorRead Q e o y h b)
    (bu : CountDvd Q e o b u) (back : OPFreePeriod Q e o d p y) :
    IntrinsicSum Q s e D' ∧ SameRow Q y s ∧ SameRow Q b D' := by
  have one := count_one w
  have ht := rc_succ pd.1 three
  have hS := count_add w ht (rc_succ ht four) seven
  have fs := (op_hex_lower w two three four five hs sl).1
  have ed : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  obtain ⟨i,m,hi,di,me⟩ := (count_class_quotient w pd.1 pd.2.1 one ed).mp
    (op_odd w two (rpow_count full) oj)
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hs.1) hi
  obtain ⟨z,_,sx⟩ := cd_mul w hs.1 (op_period_power_count w hs.1 short)
  obtain ⟨n,il⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨g,ze⟩ := (an_group w).reversible.toProbeSum.total z e
  have ij := az_rotate w ((ri_double w two).mp di) il me
  have gd := op_hex_half w two pd hp odd pow (count_add w hS hS fourteen) ps sa hs oj full power
    bu back short il ij sx ze
  have zd := op_fort_back_factor w two three four seven fourteen hs sl short il sx ze gd
  have io := op_fort_back_low w two three four five seven fourteen hs fs short sx zd
  have xe := rpow_congr w short (rpow_zero (cd_axis w hs.1)) am_refl io
  have zs := am_congr w sx (am_one_right w (cd_axis w hs.1)) am_refl xe
  have se := (ag_rows w zs am_refl am_refl).mp zd
  have je := am_trans (am_rev ((rc_add_zero w io).mp (an_swap w ij)))
    (am_rev ((rc_add_zero w io).mp (an_swap w il)))
  have ys := rpow_congr w full (rpow_one w (cd_axis w hs.1)) am_refl je
  obtain ⟨c,v,prime,_⟩ := divisor_read_exists w hs.1 hs.2.1
  have bv := (divisor_read_unique w power prime ys).2
  exact ⟨se,ys,am_trans bv ((an_group w).single (divisor_prime w hs prime).2 se)⟩

#print axioms op_fort_back_special
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
