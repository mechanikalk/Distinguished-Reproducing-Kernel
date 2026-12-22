import OPQuintPeriod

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

/-- The exact fourth power is unique. Removing it leaves
    only higher powers in the remaining reading. -/
theorem op_quint_rest {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e g) (five : IntrinsicSum Q g e F)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r p)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (hq : CountPrime Q e o q) (qt : rpow_at Q e o q F u) (qe : CongruentCount Q e o r u e)
    (tq : am_mul Q e o F q v) (xv : CongruentCount Q e o r x v) (tx : CountDvd Q e o F x)
    (odd : ¬ CountDvd Q e o d x)
    (rule : ∀ l, CountPrime Q e o l → CountDvd Q e o l x →
      ∃ g b n, rpow_at Q e o r g b ∧ IntrinsicSum Q r b n ∧ CongruentCount Q e o l n d)
    (hz : CountPrime Q e o z) (zx : CountDvd Q e o z x) (tj : CountMultiplicity Q e o z x g)
    (full : rpow_at Q e o z g y) (power : DivisorRead Q e o y h b) (br : SameRow Q b r) :
    ∃ m, rc_count Q e o m ∧ am_mul Q e o y m x ∧ OPFreePeriod Q e o r p m ∧
      (CountDvd Q e o F m → OPFreePeriod Q e o r p F) := by
  obtain ⟨i,n,m,h',b',c',s',ti,zi,nm,free,scan,base,_,bs⟩ := op_split_read w hz read
  have hm := (count_read_counts w base.2).1
  have hy := (count_read_counts w power.2).1
  have bs' := aq_comm w bs (cd_axis w (count_read_counts w base.2).2.2)
  have rest := cd_trans w (show CountDvd Q e o s' s from ⟨b',(count_read_counts w scan.2).2.2,bs'⟩) sa
  have ny := rpow_congr w zi full am_refl (tally_unique w (hit_weight w z) ti tj)
  have ym := am_move w nm ny am_refl am_refl
  have none : ¬ OPExactDonor Q e o r m := by
    rintro ⟨l,j,a',f',v',hl,lm,tl,lj,other,vr⟩
    have diff : ¬ SameRow Q z l := fun eq => free (cd_move w lm (am_rev eq) am_refl)
    have missing := (multiplicity_power w hz full l).2 diff
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1
    have lx := cd_trans w lm (show CountDvd Q e o m x from ⟨y,hy,aq_comm w ym (cd_axis w hm)⟩)
    have jd := op_quint_length w two three four five hr rd pow read sa hq qt qe tq xv tx odd rule
      hl lx (tally_product w missing tl ym zero) lj other vr
    exact diff (op_exact_base w hz hl ((multiplicity_support w hz tj).mp zx) full lj
      power other (am_rev jd) (am_trans br (am_rev vr)))
  exact ⟨m,hm,ym,op_quint_period w two (op_five_prime w two three four five) hr rd pow rr
    base rest none⟩

#print axioms op_quint_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
