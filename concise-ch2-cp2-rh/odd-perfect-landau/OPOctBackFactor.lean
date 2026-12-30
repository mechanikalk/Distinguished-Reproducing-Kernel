import OPOctBackReturn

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

/-- The nonunit divisors of the square of three are three and nine. -/
theorem op_oct_nine {N : X} (w : rw_marked Q e o f M D P)
    (ht : CountPrime Q e o t) (tt : am_mul Q e o t t N) (hq : rc_count Q e o q)
    (ne : ¬ SameRow Q q e) (qn : CountDvd Q e o q N) :
    SameRow Q q t ∨ SameRow Q q N := by
  obtain ⟨r,hr,tr⟩ := (cd_decide w ht.1 hq).resolve_right fun miss => by
    obtain ⟨i,hi,qi⟩ := op_peel w ht ht.1 tt hq miss qn
    have ie := (ht.2.2.2 q i hq hi qi).resolve_left ne
    exact miss (cd_move w (cd_self w ht.1) am_refl
      (am_congr w qi (am_one_right w (cd_axis w hq)) am_refl ie))
  obtain ⟨i,hi,ri⟩ := op_unscale w ht.2.1 hr tr tt qn
  rcases ht.2.2.2 r i hr hi ri with re|ie
  · exact .inl (am_congr w tr (am_one_right w (cd_axis w ht.1)) am_refl re)
  exact .inr (am_congr w tr tt am_refl
    (am_rev (am_congr w ri (am_one_right w (cd_axis w hr)) am_refl ie)))

/-- Since the exceptional prime is at least five, a nonunit
    preceding power would make its next power at least twenty.
    Even the successor of that power has to divide eighteen. -/
theorem op_oct_low {F N E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (hs : CountPrime Q e o s) (fs : Within Q e o F s)
    (short : rpow_at Q e o s i x) (sx : am_mul Q e o s x z)
    (ze : IntrinsicSum Q z e g) (ge : CountDvd Q e o g E) : SameRow Q i o := by
  refine (hs_row_cases w i o).resolve_right ?_
  intro ni
  have ht := count_prime_three w two three
  have hf := rc_succ (rc_succ ht.1 four) five
  have ti := (multiplicity_power w hs short s).1 am_refl
  have xs := divisor_within w hs.1 (tally_input w ti).2 ((multiplicity_support w hs ti).mpr ni)
  obtain ⟨T,ten⟩ := (an_group w).reversible.toProbeSum.total F F
  obtain ⟨U,twenty⟩ := (an_group w).reversible.toProbeSum.total T T
  have lf : Within Q e o l F := ⟨e,count_one w,five⟩
  have ff : Within Q e o F F := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have nt := op_limit_add w ff lf (op_deca_back_nine w two three four five tt) ten
  have eu := op_limit_add w nt nt ((ri_double w two).mp de) twenty
  have prod := am_compose w (op_four w two three four)
    ((ri_double w two).mpr ten) ((ri_double w two).mpr twenty)
  have uz := op_mul_limits w hs.1 hf (within_trans w lf fs) (within_trans w fs xs) prod sx
  have hg := rc_succ (count_mul w hs.1 (op_period_power_count w hs.1 short) sx) ze
  have ne := aq_live w de (roc_live w (count_one w) two) (aq_live w tt ht.2.1 ht.2.1)
  exact read_no_back w ⟨e,count_one w,am_one_live w,ze⟩
    (within_trans w (divisor_within w hg ne ge) (within_trans w eu uz))

#print axioms op_oct_nine
#print axioms op_oct_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
