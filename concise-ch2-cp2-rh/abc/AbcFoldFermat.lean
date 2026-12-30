import AbcFoldKeep
import AbcFoldPeel
import AbcFoldTest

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

variable {A B C G U H E : X}

/-- For each new prime, the same multiplicity is visible in the
    difference at the prime predecessor. -/
theorem abc_fold_fermat (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o u g v n r) (out : AbcPoint Q e o x y z m s)
    (hd : CountPrime Q e o d) (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (hE : rc_count Q e o E) (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (unit : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i d →
      CongruentCount Q e o i E e)
    (cop : CountCoprime Q e o n E) (hp : CountPrime Q e o p) (pE : CountDvd Q e o p E)
    (hl : rc_count Q e o l) (pred : IntrinsicSum Q l e p) :
    CountDvd Q e o d l ∧
    ∀ j A C G, rpow_at Q e o p j A → rpow_at Q e o u l C → rpow_at Q e o v l G →
      (CountDvd Q e o A E ↔ CongruentCount Q e o A C G) := by
  obtain ⟨pu,pv,diff,apart,all⟩ := abc_fold_witness w base out hd.1 hd.2.1 hE dE gq unit cop hp pE
  have hv := (abc_positive w base).1
  have dl := abc_fold_order w base.1 hv hd hp pu pv ux vz diff apart hl pred
  refine ⟨dl,?_⟩
  intro j A C G pj ul vl
  obtain ⟨k,hk,dk⟩ := dl
  have nl : ¬ SameRow Q l o := fun lo =>
    hp.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w pred)))
  have nk := fun ko => nl ((am_zero w dk).mpr (.inr ko))
  have pk : ¬ CountDvd Q e o p k := fun hit =>
    read_no_back w (show Smaller Q e o l p from ⟨e,count_one w,am_one_live w,pred⟩)
      (divisor_within w hp.1 nl (cd_trans w hit ⟨d,hd.1,aq_comm w dk (cd_axis w hk)⟩))
  obtain ⟨_,_,xk,_⟩ := rpow_total w (cd_axis w out.1) hk
  obtain ⟨_,_,zk,_⟩ := rpow_total w (cd_axis w (abc_positive w out).1) hk
  have xC := rpow_move w xk am_refl am_refl (rpow_unique w (abc_power_iterate w ux xk dk) ul)
  have zG := rpow_move w zk am_refl am_refl (rpow_unique w (abc_power_iterate w vz zk dk) vl)
  have py := residue_gap_dvd w hp.1 out.2.1 out.2.2.2.2.2.1 diff
  exact (all j A pj).trans (abc_fold_keep w out hp py hk nk pk xC zG pj)

#print axioms abc_fold_fermat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
