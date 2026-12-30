import OPClassElevenBack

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

/-- The successor g of a positive power of s is even. If g
    divides 2I with I prime, then g = 2I, since g = 2 would
    make the power of s equal one. -/
theorem op_class_eleven_factor {I E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hi : CountPrime Q e o I)
    (double : am_mul Q e o d I E) (hs : CountPrime Q e o s)
    (sl : CongruentCount Q e o l s e) (short : rpow_at Q e o s i x)
    (ie : IntrinsicSum Q i e n) (sx : am_mul Q e o s x z)
    (ze : IntrinsicSum Q z e g) (ge : CountDvd Q e o g E) : IntrinsicSum Q z e E := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have se := crt_restrict w hd nd ⟨d,hd,op_four w two three four⟩ sl
  have gd := residue_add_right w hd nd (op_period_raise w hd nd se (rpow_succ short ie sx))
    one ze two
  obtain ⟨q,hq,dq⟩ := residue_dvd_transport w hd (residue_symm gd) (cd_self w hd)
  obtain ⟨r,hr,qr⟩ := op_unscale w nd hq dq double ge
  have ne : ¬ SameRow Q q e := by
    intro qe
    have eq := am_congr w dq (am_one_right w (cd_axis w hd)) am_refl qe
    have xe := am_move w sx am_refl am_refl (rc_injective w ze two eq)
    exact hs.2.2.1 (factor_one w hs.1 (op_period_power_count w hs.1 short) xe).1
  have re := (hi.2.2.2 q r hq hr qr).resolve_left ne
  have iq := am_congr w qr (am_one_right w (cd_axis w hq)) am_refl re
  exact (ag_rows w am_refl am_refl (am_congr w double dq am_refl iq)).mpr ze

/-- For 22 the half power would be 3·7, even though the
    exceptional prime differs from seven. -/
theorem op_class_eleven_half {S I E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (eleven : IntrinsicSum Q S l I) (double : am_mul Q e o d I E)
    (hi : CountPrime Q e o I) (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (pe : ¬ CountDvd Q e o p E)
    (ea : am_mul Q e o E a u) (hs : CountPrime Q e o s)
    (sl : CongruentCount Q e o l s e) (oj : ¬ CountDvd Q e o d j)
    (full : rpow_at Q e o s j y) (power : DivisorRead Q e o y h b)
    (bu : CountDvd Q e o b u) (back : OPFreePeriod Q e o d p y) : False := by
  have one := count_one w
  have ht := rc_succ pd.1 three
  have hS := op_seven_prime w two three four seven
  have ed : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  obtain ⟨i,m,hi',di,me⟩ := (count_class_quotient w pd.1 pd.2.1 one ed).mp
    (op_odd w two (rpow_count full) oj)
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hs.1) hi'
  obtain ⟨z,_,sx⟩ := cd_mul w hs.1 (op_period_power_count w hs.1 short)
  obtain ⟨n,il⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨g,ze⟩ := (an_group w).reversible.toProbeSum.total z e
  have ij := az_rotate w ((ri_double w two).mp di) il me
  have ge := op_hex_half w two pd hp odd pow (count_mul w pd.1 hi.1 double) pe ea hs oj full
    power bu back short il ij sx ze
  have zd := op_class_eleven_factor w two three four hi double hs sl short il sx ze ge
  obtain ⟨r,_,ts⟩ := cd_mul w ht hS.1
  have re := op_class_eleven_product w two three four seven eleven double ts
  have sz : CountDvd Q e o S z :=
    ⟨t,ht,am_move w (aq_comm w ts (cd_axis w hS.1)) am_refl am_refl (rc_injective w re zd am_refl)⟩
  have diff := op_fort_back_class w two three four seven hs sl
  exact (multiplicity_support w hS ((multiplicity_power w hs (rpow_succ short il sx) S).2 diff)).mp
    sz am_refl

#print axioms op_class_eleven_factor
#print axioms op_class_eleven_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
