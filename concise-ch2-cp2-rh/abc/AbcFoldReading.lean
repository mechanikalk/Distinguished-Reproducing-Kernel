import AbcFoldFermat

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

variable {H A E U V : X}

/-- A test on two pairs of powers of the roots. No radical,
    difference quotient or powered sum is used in the test. -/
def AbcFoldReading (Q : X → X → Prop) (e o u v n x z U : X) : Prop :=
  rc_count Q e o U ∧ (¬ SameRow Q U o) ∧
    ∀ p j A B l C G, CountPrime Q e o p → (¬ SameRow Q j o) →
      rpow_at Q e o p j A → am_mul Q e o p A B → rc_count Q e o l → IntrinsicSum Q l e p →
      rpow_at Q e o u l C → rpow_at Q e o v l G →
      (CountDvd Q e o A U ↔ (¬ CountDvd Q e o p n) ∧ CongruentCount Q e o p x z ∧
        CongruentCount Q e o B C G)

theorem abc_fold_reading_unique (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (a : AbcFoldReading Q e o u v n x z U) (b : AbcFoldReading Q e o u v n x z V) :
    SameRow Q U V := by
  refine abc_fold_power_unique w a.1 a.2.1 b.1 b.2.1 ?_
  intro p j A hp nj pj
  obtain ⟨l,hl,lp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨B,_,pA⟩ := cd_mul w hp.1 (abc_power_count w hp.1 pj)
  obtain ⟨C,_,ul,_⟩ := rpow_total w (cd_axis w hu) hl
  obtain ⟨G,_,vl,_⟩ := rpow_total w (cd_axis w hv) hl
  exact (a.2.2 p j A B l C G hp nj pj pA hl lp ul vl).trans
    (b.2.2 p j A B l C G hp nj pj pA hl lp ul vl).symm

theorem abc_fold_reading (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o u g v n r) (out : AbcPoint Q e o x y z m s)
    (hd : CountPrime Q e o d) (dd : am_mul Q e o d d H)
    (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (all : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e ∧ CountDvd Q e o i g)
    (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (unit : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i d →
      CongruentCount Q e o i E e)
    (cop : CountCoprime Q e o n E) (rad : AbcRadical Q e o E b)
    (hU : rc_count Q e o U) (bU : am_mul Q e o b U E) :
    AbcFoldReading Q e o u v n x z U ∧
    ∀ a, rc_count Q e o a → CountDvd Q e o a E → CongruentCount Q e o d a e := by
  have step := fun p hp pE l hl pred =>
    abc_fold_fermat w base out hd ux vz hE dE gq unit cop
      (show CountPrime Q e o p from hp) pE (show rc_count Q e o l from hl) pred

  refine ⟨⟨hU,fun Uo => nE ((am_zero w bU).mpr (.inr Uo)),?_⟩,?_⟩
  · intro p j A B l C G hp nj pj pA hl pred ul vl
    obtain ⟨k,jk⟩ := (an_group w).reversible.toProbeSum.total j e
    have pk := rpow_succ pj jk pA
    constructor
    · intro AU
      have pU := cd_trans w (abc_fold_divides w hp.1 nj pj) AU
      have pE := cd_trans w pU ⟨b,rad.1,aq_comm w bU (cd_axis w hU)⟩
      have BE := (abc_fold_peel w hE nE rad hU bU hp pE pj pA).mp AU
      have diff := (abc_fold_witness w base out hd.1 hd.2.1 hE dE gq unit cop hp pE).2.2.1
      exact ⟨fun pn => hp.2.2.1 (cop p hp.1 pn pE),diff,
        ((step p hp pE l hl pred).2 k B C G pk ul vl).mp BE⟩
    rintro ⟨miss,diff,CG⟩
    obtain ⟨_,prod,last⟩ := base.2.2.2.2.2.2.1
    have pE := abc_fold_test w base.1 base.2.1 (abc_positive w base).1 prod last hd.1 hd.2.1
      (count_square_bound w hd.1 dd) all hE dE gq out.2.2.2.2.2.1 hp miss diff
    exact (abc_fold_peel w hE nE rad hU bU hp pE pj pA).mpr
      (((step p hp pE l hl pred).2 k B C G pk ul vl).mpr CG)
  intro a ha aE
  refine abc_fresh_divisors w nE hd.1 hd.2.1 ?_ ha aE
  intro p hp pE
  obtain ⟨l,hl,lp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  exact ⟨l,hl,lp,(step p hp pE l hl lp).1⟩

#print axioms AbcFoldReading
#print axioms abc_fold_reading_unique
#print axioms abc_fold_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
