import OPMixedOnly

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

/-- After removing the exact square no exact contribution remains.
    Both the complement and each of its prime bases return modulo r²
    at lengths missing r. We retain the return of three if present. -/
theorem op_mixed_rest (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r p)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (hq : CountPrime Q e o q) (qt : rpow_at Q e o q t u) (qe : CongruentCount Q e o r u e)
    (tq : am_mul Q e o t q v) (xv : CongruentCount Q e o r x v) (tx : CountDvd Q e o t x)
    (odd : ¬ CountDvd Q e o d x)
    (rule : ∀ l, CountPrime Q e o l → CountDvd Q e o l x → (¬ SameRow Q l t) →
      ∃ g b n, rpow_at Q e o r g b ∧ IntrinsicSum Q r b n ∧ CongruentCount Q e o l n d)
    (hz : CountPrime Q e o z) (zx : CountDvd Q e o z x) (tj : CountMultiplicity Q e o z x d)
    (full : rpow_at Q e o z d y) (power : DivisorRead Q e o y h b) (br : SameRow Q b r) :
    ∃ m, rc_count Q e o m ∧ am_mul Q e o y m x ∧ OPFreePeriod Q e o r p m ∧
      (CountDvd Q e o t m → OPFreePeriod Q e o r p t) := by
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
    have jd := op_mixed_only w two three hr rd pow read sa hq qt qe tq xv tx odd rule
      hl lx (tally_product w missing tl ym zero) lj other vr
    exact diff (op_exact_base w hz hl ((multiplicity_support w hz tj).mp zx) full lj
      power other (am_rev jd) (am_trans br (am_rev vr)))
  refine ⟨m,hm,ym,(op_pure_period w two hr rd pow rr base rest).resolve_left none,?_⟩
  intro tm
  have ht := count_prime_three w two three
  obtain ⟨j,l,g,i',v',f',u',tl,tj',_,_,other,tail,_,vu⟩ := op_split_read w ht base
  have va := cd_trans w (show CountDvd Q e o v' s' from ⟨u',(count_read_counts w tail.2).2.2,vu⟩) rest
  have rv := op_donor_power_hit w hr pow ht tj' other ((multiplicity_support w ht tl).mp tm) va
  have ne : ¬ SameRow Q v' e := by
    intro eq
    obtain ⟨u'',hu,ru⟩ := cd_move w rv am_refl eq
    exact hr.2.2.1 (factor_one w hr.1 hu ru).1
  have vr : ¬ SameRow Q v' r := fun eq => none ⟨t,j,l,i',v',ht,tm,tl,tj',other,eq⟩
  have pv := (op_pure_twice w hr pow rr (count_read_counts w other.2).2.2 va ne).resolve_left vr
  obtain ⟨l',je⟩ := (an_group w).reversible.toProbeSum.total j e
  exact op_mixed_free_base w hr rr ht tj' other pv je
    (op_donor_length_free w two hr rd pow ht tj' other je va)

#print axioms op_mixed_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
