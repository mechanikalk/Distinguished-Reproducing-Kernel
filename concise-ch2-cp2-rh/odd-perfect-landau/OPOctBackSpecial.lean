import OPOctBackFactor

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

/-- Writing j as i + (i+1), the half-power test places
    s^(i+1)+1 in eighteen. The size bound forces i to vanish,
    so the exceptional block is s and its reading is s+1. -/
theorem op_oct_special {F N E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (pd : CountPrime Q e o d) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (pe : ¬ CountDvd Q e o p E)
    (ea : am_mul Q e o E a u) (hs : CountPrime Q e o s)
    (sl : CongruentCount Q e o l s e) (oj : ¬ CountDvd Q e o d j)
    (full : rpow_at Q e o s j y) (power : DivisorRead Q e o y h b)
    (bu : CountDvd Q e o b u) (back : OPFreePeriod Q e o d p y) :
    SameRow Q y s ∧ IntrinsicSum Q s e b ∧ CountDvd Q e o b E := by
  have one := count_one w
  have ht := rc_succ pd.1 three
  have he := count_mul w pd.1 (count_mul w ht ht tt) de
  have fs := (op_hex_lower w two three four five hs sl).1
  have ed : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  obtain ⟨i,m,hi,di,me⟩ := (count_class_quotient w pd.1 pd.2.1 one ed).mp
    (op_odd w two (rpow_count full) oj)
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hs.1) hi
  obtain ⟨z,_,sx⟩ := cd_mul w hs.1 (op_period_power_count w hs.1 short)
  obtain ⟨n,il⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨g,ze⟩ := (an_group w).reversible.toProbeSum.total z e
  have ij := az_rotate w ((ri_double w two).mp di) il me
  have ge := op_hex_half w two pd hp odd pow he pe ea hs oj full power bu back short il ij sx ze
  have io := op_oct_low w two three four five tt de hs fs short sx ze ge
  have xe := rpow_congr w short (rpow_zero (cd_axis w hs.1)) am_refl io
  have zs := am_congr w sx (am_one_right w (cd_axis w hs.1)) am_refl xe
  have se := (ag_rows w zs am_refl am_refl).mp ze
  have je := am_trans (am_rev ((rc_add_zero w io).mp (an_swap w ij)))
    (am_rev ((rc_add_zero w io).mp (an_swap w il)))
  have ys := rpow_congr w full (rpow_one w (cd_axis w hs.1)) am_refl je
  obtain ⟨c,v,prime,_⟩ := divisor_read_exists w hs.1 hs.2.1
  have bv := (divisor_read_unique w power prime ys).2
  have sb := (ag_rows w am_refl am_refl (am_rev bv)).mp (divisor_prime w hs prime).2
  exact ⟨ys,sb,cd_move w ge ((an_group w).single se sb) am_refl⟩

/-- Removing two from the special reading leaves three or
    nine. Cancel that factor from the reading of the square. -/
theorem op_oct_cases {F N E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (hs : CountPrime Q e o s) (se : IntrinsicSum Q s e g)
    (ge : CountDvd Q e o g E) (hq : rc_count Q e o q) (dq : am_mul Q e o d q g)
    (ha : rc_count Q e o a) (na : am_mul Q e o N a n) (qv : am_mul Q e o q v n) :
    (SameRow Q s F ∧ am_mul Q e o t a v) ∨ (IntrinsicSum Q s e E ∧ SameRow Q v a) := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have qn := op_unscale w (roc_live w (count_one w) two) hq dq de ge
  have ne : ¬ SameRow Q q e := fun qe => hs.2.2.1
    (rc_injective w se two (am_congr w dq (am_one_right w (cd_axis w hd)) am_refl qe))
  rcases op_oct_nine w ht tt hq ne qn with qt|qn'
  · have six := (ri_double w two).mp (am_move w dq am_refl qt am_refl)
    have fe := bezout_translate w three (az_rotate w four two five) six
    obtain ⟨b,_,ta⟩ := cd_mul w ht.1 ha
    have bv := (am_cancel w ht.2.1 (op_reassociate w tt ta na)
      (am_move w qv qt am_refl am_refl)).mpr am_refl
    exact .inl ⟨rc_injective w se fe am_refl,am_move w ta am_refl am_refl bv⟩
  exact .inr ⟨(ag_rows w am_refl am_refl (am_congr w dq de am_refl qn')).mp se,
    (am_cancel w (aq_live w tt ht.2.1 ht.2.1) (am_move w qv qn' am_refl am_refl) na).mpr am_refl⟩

#print axioms op_oct_special
#print axioms op_oct_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
