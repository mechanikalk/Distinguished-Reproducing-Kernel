import OPTriLengthNine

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

/-- The exact contribution is a unique full square. Removing
    it leaves a return modulo r² at an exponent missing r,
    also for three whenever three remains in the complement. -/
theorem op_tri_rest {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r p)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (tt : am_mul Q e o t t N) (hv : rc_count Q e o v) (tv : am_mul Q e o N v x)
    (cube : rpow_at Q e o v t u) (ue : CongruentCount Q e o r u e)
    (odd : ¬ CountDvd Q e o d x)
    (rule : ∀ l, CountPrime Q e o l → CountDvd Q e o l x → (¬ SameRow Q l t) →
      ∃ g b n, rpow_at Q e o r g b ∧ IntrinsicSum Q r b n ∧ CongruentCount Q e o l n d)
    (hz : CountPrime Q e o z) (zx : CountDvd Q e o z x) (tj : CountMultiplicity Q e o z x j)
    (full : rpow_at Q e o z j y) (power : DivisorRead Q e o y h b) (br : SameRow Q b r) :
    SameRow Q j d ∧ ∃ m, rc_count Q e o m ∧ am_mul Q e o y m x ∧
      OPFreePeriod Q e o r p m ∧ (CountDvd Q e o t m → OPFreePeriod Q e o r p t) := by
  have jd := op_tri_length_nine w two three hr rd pow read sa tt hv tv cube ue odd rule
    hz zx tj full power br
  obtain ⟨i,n,m,h',b',c',s',ti,zi,nm,free,scan,base,_,bs⟩ := op_split_read w hz read
  have hm := (count_read_counts w base.2).1
  have hy := (count_read_counts w power.2).1
  have bs' := aq_comm w bs (cd_axis w (count_read_counts w base.2).2.2)
  have rest := cd_trans w (show CountDvd Q e o s' s from ⟨b',(count_read_counts w scan.2).2.2,bs'⟩) sa
  have ny := rpow_congr w zi full am_refl (tally_unique w (hit_weight w z) ti tj)
  have ym := am_move w nm ny am_refl am_refl
  have none : ¬ OPExactDonor Q e o r m := by
    rintro ⟨l,j',a',f',v',hl,lm,tl,lj,other,vr⟩
    have diff : ¬ SameRow Q z l := fun eq => free (cd_move w lm (am_rev eq) am_refl)
    have missing := (multiplicity_power w hz full l).2 diff
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j').1
    have lx := cd_trans w lm (show CountDvd Q e o m x from ⟨y,hy,aq_comm w ym (cd_axis w hm)⟩)
    have ld := op_tri_length_nine w two three hr rd pow read sa tt hv tv cube ue odd rule
      hl lx (tally_product w missing tl ym zero) lj other vr
    exact diff (op_exact_base w hz hl ((multiplicity_support w hz tj).mp zx) full lj
      power other (am_trans jd (am_rev ld)) (am_trans br (am_rev vr)))
  exact ⟨jd,m,hm,ym,op_quint_period w two (count_prime_three w two three) hr rd pow rr
    base rest none⟩

#print axioms op_tri_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
