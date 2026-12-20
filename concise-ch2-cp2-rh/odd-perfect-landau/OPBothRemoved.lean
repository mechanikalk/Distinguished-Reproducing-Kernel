import OPTurnHit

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

/-- An odd perfect reading cannot afford the four forced by a
    shared prime. All copies of q must then be supplied by the
    cofactor left after removing both full powers. -/
theorem op_both_removed (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n)
    (pp : am_mul Q e o p p x) (xe : IntrinsicSum Q x e u) (qu : CountDvd Q e o q u) :
    ∃ k a m h b j r y i v, CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
      am_mul Q e o a m n ∧ (¬ CountDvd Q e o p m) ∧ DivisorRead Q e o a h b ∧
      (¬ CountDvd Q e o q b) ∧ CountMultiplicity Q e o q n j ∧ rpow_at Q e o q j r ∧
      am_mul Q e o r y m ∧ (¬ CountDvd Q e o q y) ∧ (¬ CountDvd Q e o p y) ∧
      DivisorRead Q e o y i v ∧ CountDvd Q e o r v := by
  have hn := (count_read_counts w read.2).1
  have hd := rc_succ (count_one w) two
  obtain ⟨z,_,dz⟩ := cd_mul w hd hn
  have zs := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dz) perfect
  have dn := am_move w dz am_refl am_refl zs
  have miss : ¬ CountDvd Q e o l s := fun ls => odd
    (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four) dn ls)
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qn)
  obtain ⟨k,a,m,h,b,g,f',tk,pow,am,free,power,base,_,bf⟩ := op_split_read w hp read
  have nb : ¬ CountDvd Q e o q b := by
    intro qb
    have lb := op_turn_four w two three four hp op' hq oq pp xe qu pow power qb
    exact miss (op_donor_return w read hp tk pow power lb)
  obtain ⟨j,r,y,h',b',i,v,tj,qr,ry,ny,second,last,miss',bv⟩ := op_split_read w hq base
  have pq : ¬ SameRow Q p q := by
    intro same
    have qx := cd_move w (show CountDvd Q e o p x from ⟨p,hp.1,pp⟩) same am_refl
    obtain ⟨t,ht,qt⟩ := cd_diff w hq.1 (count_one w) qx qu xe
    exact hq.2.2.1 (factor_one w hq.1 ht qt).1
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1
  have full := tally_product w ((multiplicity_power w hp pow q).2 pq) tj am zero
  have rn := (multiplicity_power_test w hq full qr).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have rf := op_power_cancel w hq qr (count_read_counts w power.2).2.2
    (count_read_counts w base.2).2.2 nb bf (cd_add w rn rn perfect)
  have rv := op_power_cancel w hq qr (count_read_counts w second.2).2.2
    (count_read_counts w last.2).2.2 miss' bv rf
  have ym : CountDvd Q e o y m :=
    ⟨r,(count_read_counts w second.2).1,aq_comm w ry (cd_axis w (count_read_counts w last.2).1)⟩
  exact ⟨k,a,m,h,b,j,r,y,i,v,tk,pow,am,free,power,nb,full,qr,ry,ny,
    fun py => free (cd_trans w py ym),last,rv⟩

#print axioms op_both_removed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
