import AbcDirectData
import AbcDirectFresh
import AbcDirectSplit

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

variable {U B : X}

/-- Each new prime already compares the given endpoints at the
    predecessor of the prime. The degree need only miss the gap. -/
theorem abc_direct_fermat (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r)
    (hd : CountPrime Q e o d) (data : AbcDirectData Q e o a b c d x y z m s q U)
    (cop : CountCoprime Q e o n q) (hp : CountPrime Q e o p) (pq : CountDvd Q e o p q)
    (hl : rc_count Q e o l) (pred : IntrinsicSum Q l e p) :
    CountDvd Q e o d l ∧
    ∀ j A C G, rpow_at Q e o p j A → rpow_at Q e o a l C → rpow_at Q e o c l G →
      (CountDvd Q e o A q ↔ CongruentCount Q e o A C G) := by
  obtain ⟨⟨ax,cz,_⟩,out,hq,bq⟩ := data
  obtain ⟨pa,pc,diff,apart,all⟩ := abc_direct_witness w base out hq bq cop hp pq
  have dl := abc_fold_order w base.1 (abc_positive w base).1 hd hp pa pc ax cz diff apart hl pred
  refine ⟨dl,?_⟩
  intro j A C G pj al cl
  obtain ⟨k,hk,dk⟩ := dl
  have nl : ¬ SameRow Q l o := fun lo =>
    hp.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w pred)))
  have nk := fun ko => nl ((am_zero w dk).mpr (.inr ko))
  have pk : ¬ CountDvd Q e o p k := fun hit =>
    read_no_back w (show Smaller Q e o l p from ⟨e,count_one w,am_one_live w,pred⟩)
      (divisor_within w hp.1 nl (cd_trans w hit ⟨d,hd.1,aq_comm w dk (cd_axis w hk)⟩))
  obtain ⟨_,_,xk,_⟩ := rpow_total w (cd_axis w out.1) hk
  obtain ⟨_,_,zk,_⟩ := rpow_total w (cd_axis w (abc_positive w out).1) hk
  have xC := rpow_move w xk am_refl am_refl (rpow_unique w (abc_power_iterate w ax xk dk) al)
  have zG := rpow_move w zk am_refl am_refl (rpow_unique w (abc_power_iterate w cz zk dk) cl)
  have py := residue_gap_dvd w hp.1 out.2.1 out.2.2.2.2.2.1 diff
  exact (all j A pj).trans (abc_fold_keep w out hp py hk nk pk xC zG pj)

/-- For a prime degree missing the gap, all extra repetitions in
    the new gap come from the quotient itself. -/
theorem abc_direct_reading (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (hd : CountPrime Q e o d)
    (db : ¬ CountDvd Q e o d b) (data : AbcDirectData Q e o a b c d x y z m s q U) :
    CountCoprime Q e o n q ∧
    (∃ B, AbcRadical Q e o q B ∧ am_mul Q e o r B s ∧ am_mul Q e o B U q) ∧
    AbcFoldReading Q e o a c n x z U ∧
    (∀ T, AbcFoldReading Q e o a c n x z T → SameRow Q U T) ∧
    ∀ i, rc_count Q e o i → CountDvd Q e o i q → CongruentCount Q e o d i e := by
  obtain ⟨nU,R,rq,sU⟩ := abc_direct_equal w base hd.2.1 data
  have step {p l : X} := abc_direct_fermat w (p := p) (l := l) base hd data
  obtain ⟨⟨ax,cz,_,hU,_⟩,out,hq,bq⟩ := data
  have cop := abc_direct_fresh w base out hd db ax cz hq bq
  have nq : ¬ SameRow Q q o := fun qo => out.2.2.2.1 ((am_zero w bq).mpr (.inr qo))
  obtain ⟨B,rad⟩ := abc_radical_exists w hq nq
  have rB := abc_direct_split w base out hd.2.1 ax cz hq bq cop rad
  obtain ⟨Q',hQ,BU⟩ := cd_mul w rad.1 hU
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w base
  obtain ⟨T,_,rQ⟩ := cd_mul w hr hQ
  have eq := (am_cancel w nr rQ rq).mpr (am_congr w (am_compose w rB BU rQ) sU am_refl am_refl)
  have Bq := am_move w BU am_refl am_refl eq
  have read : AbcFoldReading Q e o a c n x z U := by
    refine ⟨hU,nU,?_⟩
    intro p j A L l C G hp nj pj pA hl pred al cl
    obtain ⟨k,jk⟩ := (an_group w).reversible.toProbeSum.total j e
    have pk := rpow_succ pj jk pA
    have fresh := abc_direct_new w base out hq bq cop hp
    have hit (pq : CountDvd Q e o p q) :=
      (abc_fold_peel w hq nq rad hU Bq hp pq pj pA).trans
        ((step cop hp pq hl pred).2 k L C G pk al cl)
    constructor
    · intro AU
      have pq := cd_trans w (cd_trans w (abc_fold_divides w hp.1 nj pj) AU)
        (show CountDvd Q e o U q from ⟨B,rad.1,aq_comm w Bq (cd_axis w hU)⟩)
      exact ⟨(fresh.mp pq).1,(fresh.mp pq).2,(hit pq).mp AU⟩
    rintro ⟨miss,diff,CG⟩
    exact (hit (fresh.mpr ⟨miss,diff⟩)).mpr CG
  refine ⟨cop,⟨B,rad,rB,Bq⟩,read,fun _ => abc_fold_reading_unique w base.1 hc read,?_⟩
  intro i hi iq
  refine abc_fresh_divisors w nq hd.1 hd.2.1 ?_ hi iq
  intro p hp pq
  obtain ⟨l,hl,lp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  exact ⟨l,hl,lp,(step cop hp pq hl lp).1⟩

#print axioms abc_direct_fermat
#print axioms abc_direct_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
