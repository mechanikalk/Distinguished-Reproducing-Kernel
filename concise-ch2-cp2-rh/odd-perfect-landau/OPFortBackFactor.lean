import OPFortBackReturn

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

/-- The successor of the half power is even. If it divides
    fourteen, removing two leaves a divisor of seven. That
    divisor cannot be one, as the power is a multiple of s. -/
theorem op_fort_back_factor {S D' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (fourteen : IntrinsicSum Q S S D') (hs : CountPrime Q e o s)
    (sl : CongruentCount Q e o l s e) (short : rpow_at Q e o s i x)
    (ie : IntrinsicSum Q i e n) (sx : am_mul Q e o s x z)
    (ze : IntrinsicSum Q z e g) (gd : CountDvd Q e o g D') : IntrinsicSum Q z e D' := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have hS := op_seven_prime w two three four seven
  have ds := (ri_double w two).mpr fourteen
  have se := crt_restrict w hd nd ⟨d,hd,op_four w two three four⟩ sl
  have ge := residue_add_right w hd nd (op_period_raise w hd nd se (rpow_succ short ie sx))
    one ze two
  obtain ⟨q,hq,dq⟩ := residue_dvd_transport w hd (residue_symm ge) (cd_self w hd)
  obtain ⟨r,hr,qr⟩ := op_unscale w nd hq dq ds gd
  have ne : ¬ SameRow Q q e := by
    intro qe
    have eq := am_congr w dq (am_one_right w (cd_axis w hd)) am_refl qe
    have xe := am_move w sx am_refl am_refl (rc_injective w ze two eq)
    exact hs.2.2.1 (factor_one w hs.1 (op_period_power_count w hs.1 short) xe).1
  have re := (hS.2.2.2 q r hq hr qr).resolve_left ne
  have sq := am_congr w qr (am_one_right w (cd_axis w hq)) am_refl re
  exact (ag_rows w am_refl am_refl (am_congr w ds dq am_refl sq)).mpr ze

/-- If s^(i+1) is thirteen, a positive i would give at least
    four times five. Even twice seven fits below that product. -/
theorem op_fort_back_low {F S D' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (fourteen : IntrinsicSum Q S S D')
    (hs : CountPrime Q e o s) (fs : Within Q e o F s)
    (short : rpow_at Q e o s i x) (sx : am_mul Q e o s x z)
    (ze : IntrinsicSum Q z e D') : SameRow Q i o := by
  refine (hs_row_cases w i o).resolve_right ?_
  intro ni
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have hf := rc_succ (rc_succ (rc_succ hd three) four) five
  have ti := (multiplicity_power w hs short s).1 am_refl
  have xs := divisor_within w hs.1 (tally_input w ti).2 ((multiplicity_support w hs ti).mpr ni)
  obtain ⟨T,ten⟩ := law.reversible.toProbeSum.total F F
  obtain ⟨U,twenty⟩ := law.reversible.toProbeSum.total T T
  have lf : Within Q e o l F := ⟨e,count_one w,five⟩
  have st := op_limit_add w ⟨d,hd,az_rotate w four two five⟩ lf seven ten
  have du := op_limit_add w st st fourteen twenty
  have prod := am_compose w (op_four w two three four)
    ((ri_double w two).mpr ten) ((ri_double w two).mpr twenty)
  have uz := op_mul_limits w hs.1 hf (within_trans w lf fs) (within_trans w fs xs) prod sx
  exact read_no_back w ⟨e,count_one w,am_one_live w,ze⟩ (within_trans w du uz)

#print axioms op_fort_back_factor
#print axioms op_fort_back_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
