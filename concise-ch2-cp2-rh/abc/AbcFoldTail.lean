import AbcFoldTrial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d k : X}

/-- Above T the product of the distinct primes beyond H suffices
    with coefficient one. -/
def AbcFoldTail (Q : X → X → Prop) (e o H d k T : X) : Prop :=
  ∀ x y z m v, AbcFoldTrial Q e o H d x y z m v →
    Smaller Q e o T z → AbcEstimate Q e o z v k e

/-- A single coefficient at index 2k+1 bounds all exceptional heights
    at index k, independently of the degree. -/
theorem abc_fold_tail (w : rw_marked Q e o f M D P) {H B : X}
    (hH : rc_count Q e o H) (base : AbcFoldBase Q e o H B)
    (cut : AbcFoldPrefix Q e o H B) (all : AbcUniform Q e o)
    (hk : rc_count Q e o k) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ ∀ d, AbcFoldTail Q e o H d k T := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,kk⟩ := plus k k
  obtain ⟨j,ij⟩ := plus i e
  have hi := count_add w hk hk kk
  obtain ⟨T,hT,nT,bound⟩ :=
    abc_fold_forward w hH base cut all (rc_succ hi ij) (roc_live w hi ij)
  refine ⟨T,hT,nT,?_⟩
  rintro d x y z m v trial Tz a b c ⟨zk,⟨l,kl,vl⟩,eb⟩
  have hz := count_add w trial.1 trial.2.1 trial.2.2.2.2.2.1
  have nz := abc_add_live w trial.1 trial.2.1 trial.2.2.1 trial.2.2.2.2.2.1
  have hv := trial.2.2.2.2.2.2.2.2.1
  have vc := rpow_move w vl am_refl am_refl (am_congr w am_one_left eb am_refl am_refl)
  have ha := abc_power_count w hz zk
  have hc := abc_power_count w hv vc
  refine (abc_order w ha hc).resolve_right ?_
  intro ca
  obtain ⟨u,hu,aa⟩ := cd_mul w ha ha
  obtain ⟨q,hq,cc⟩ := cd_mul w hc hc
  obtain ⟨s,_,zu⟩ := cd_mul w hz hu
  obtain ⟨t,_,Tq⟩ := cd_mul w hT hq
  obtain ⟨L,ll⟩ := plus l l
  have lk := an_swap w ((rc_add_step w kl kk).mpr ij)
  have jL := (rc_add_step w kl lk).mp ll
  have zj := rpow_succ (rpow_add w zk zk kk aa) ij zu
  have vL := rpow_add w vc vc ll cc
  have st := bound d x y z m v trial s q t ⟨zj,⟨L,jL,vL⟩,Tq⟩
  exact abc_square_excludes w hT ha (abc_power_live w hz nz zk) Tz ca aa cc zu Tq hc st

/-- The positive coefficient T^k covers the remaining heights and
    preserves the estimate above the threshold. -/
theorem abc_fold_tail_bound (w : rw_marked Q e o f M D P) {H T I : X}
    (hH : rc_count Q e o H) {B : X} (cut : AbcFoldPrefix Q e o H B)
    (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o) (Tk : rpow_at Q e o T k I)
    (tail : AbcFoldTail Q e o H d k T) : AbcFoldAt Q e o H d k I := by
  rintro x y z m v trial a b c ⟨zk,⟨l,kl,vl⟩,Ib⟩
  obtain ⟨s,point⟩ := abc_fold_trial w trial
  obtain ⟨hz,_,hm,nm,_⟩ := abc_positive w point
  have rough := trial.2.2.2.2.2.2.2.2
  obtain ⟨u,_,nu,_,unique,_⟩ := abc_fold_rough w hH cut hm nm point.2.2.2.2.2.2.2
  have nv : ¬ SameRow Q v o := fun vo => nu (am_trans (unique v rough) vo)
  have hI := abc_power_count w hT Tk
  have hb := abc_power_count w rough.1 vl
  have nc := aq_live w Ib (abc_power_live w hT nT Tk) (abc_power_live w rough.1 nv vl)
  rcases abc_order w hz hT with zT|Tz
  · exact within_trans w (abc_power_mono w hz hT zT zk Tk)
      (divisor_within w hI nc ⟨b,hb,Ib⟩)
  have ab := tail x y z m v trial Tz a b b ⟨zk,⟨l,kl,vl⟩,am_one_left⟩
  exact within_trans w ab (divisor_within w hb nc ⟨I,hI,aq_comm w Ib (cd_axis w hb)⟩)

#print axioms AbcFoldTail
#print axioms abc_fold_tail
#print axioms abc_fold_tail_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
