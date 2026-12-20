import OPBatchDisjoint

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

/-- Each prime above the final input occurs at most once in the entire
    product. This also excludes a double occurrence in one norm. -/
theorem op_batch_once (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (da : CountDvd Q e o d a)
    (hb : rc_count Q e o b) (db : CountDvd Q e o d b) (prod : OPBatch Q e o a b n u)
    (an' : am_mul Q e o a n r) (br : IntrinsicSum Q b r z)
    (hp : CountPrime Q e o p) (zp : Smaller Q e o z p) (pp : am_mul Q e o p p h) :
    ¬ CountDvd Q e o h u := by
  have ph : CountDvd Q e o p h := ⟨p,hp.1,pp⟩
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  refine op_batch_induct prod (fun i v => ∀ k x, am_mul Q e o a i k →
    IntrinsicSum Q b k x → Smaller Q e o x p → ¬ CountDvd Q e o h v)
    ?_ ?_ r z an' br zp
  · intro i v _ ve _ _ _ _ _ hv
    obtain ⟨t,ht,pt⟩ := cd_move w (cd_trans w ph hv) am_refl ve
    exact hp.2.2.1 (factor_one w hp.1 ht pt).1
  intro i j k x c s v y old ih ij aj bk xx ce sv l m al bm mp hy
  have xm := (an_group w).single ((ag_rows w am_refl (am_congr w aj al am_refl am_refl)
    am_refl).mp bk) bm
  have xp := (op_bound w hp.1 (count_add w hb (count_mul w ha
    (rc_succ (op_batch_live w ha hb old).1 ij) aj) bk)).resolve_left
    (fun px => read_no_back w mp (within_trans w px
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xm⟩))
  obtain ⟨hi,hv,_⟩ := op_batch_live w ha hb old
  have hj := rc_succ hi ij
  have hk := count_mul w ha hj aj
  have hx := count_add w hb hk bk
  have hs := rc_succ (count_mul w hx hx xx) ce
  have miss := op_batch_disjoint w two ha na da hb db old ij aj bk xx ce hp xp
  rcases count_euclid w hp hs hv sv (cd_trans w ph hy) with ps|pv
  · have nx : ¬ SameRow Q x o := fun xo => aq_live w aj na (roc_live w hi ij)
      (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hk)
        ((ag_rows w am_refl am_refl xo).mp bk)).2
    obtain ⟨q,hq,pq⟩ := ps
    have big := op_large w hx nx xx ce hp xp hq pq
    exact big.2.1 (op_unscale w hp.2.1 hp.1 pp pq
      (op_power_cancel w hp pow hv hs (miss ⟨q,hq,pq⟩) (aq_comm w sv (cd_axis w hv)) hy))
  obtain ⟨t,ht,ai⟩ := cd_mul w ha hi
  obtain ⟨g,bt⟩ := (an_group w).reversible.toProbeSum.total b t
  have gx := (op_shift w bt bk).mpr (op_within_mul w ha ⟨e,count_one w,ij⟩ ai aj)
  have gp := (op_bound w hp.1 (count_add w hb ht bt)).resolve_left
    (fun pg => read_no_back w xp (within_trans w pg gx))
  exact ih t g ai bt gp (op_power_cancel w hp pow hs hv (fun ps => miss ps pv) sv hy)

#print axioms op_batch_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
