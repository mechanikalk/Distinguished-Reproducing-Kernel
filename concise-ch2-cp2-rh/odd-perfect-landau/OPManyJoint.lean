import OPManyEqual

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

/-- A common cofactor is the unique square hit for the
    product of all selected marks in the prescribed band. -/
theorem op_many_joint {S : X → Prop} {H L V P' Y : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hz : rc_count Q e o z) (zd : IntrinsicSum Q z d g) (unit : OPBatch Q e o g o k V)
    (prod : OPRowProduct Q e o S H P') (nH : ¬ SameRow Q H o) (pp : am_mul Q e o P' P' Y)
    (band : OPResidueBand Q e o L q)
    (marks : ∀ p, S p → CountPrime Q e o p ∧ Smaller Q e o L p ∧
      ∀ h, am_mul Q e o p p h → (CountDvd Q e o h V ↔ SameRow Q q e) ∧
        ∀ t s F W, rc_count Q e o t → Smaller Q e o t p → am_mul Q e o z t s →
          IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o h W ↔ SameRow Q t q)) :
    (CountDvd Q e o Y V ↔ SameRow Q q e) ∧
    (∃ s F W, am_mul Q e o z q s ∧ IntrinsicSum Q s d F ∧ OPBatch Q e o F o k W ∧ CountDvd Q e o Y W) ∧
    ∀ t s F W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
      IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o Y W ↔ SameRow Q t q) := by
  have hd := rc_succ (count_one w) two
  have hg := count_add w hz hd zd
  obtain ⟨hk,hv,_⟩ := op_batch_live w hg (rc_null am_refl) unit
  have primes : ∀ p, S p → CountPrime Q e o p := fun p sp => (marks p sp).1
  obtain ⟨p,sp⟩ := op_crowd_row prod nH
  obtain ⟨hp,lp,row⟩ := marks p sp
  obtain ⟨h,_,square⟩ := cd_mul w hp.1 hp.1
  have edge := op_crowd_join w prod primes pp hv
  have first : CountDvd Q e o Y V ↔ SameRow Q q e :=
    ⟨fun hit => (row h square).1.mp (edge.mp hit p h sp square),
      fun qe => edge.mpr (fun r b sr rr => ((marks r sr).2.2 b rr).1.mpr qe)⟩
  suffices all : ∀ t s F W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
      IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o Y W ↔ SameRow Q t q) by
    obtain ⟨s,hs,zq⟩ := cd_mul w hz band.1
    obtain ⟨F,sd⟩ := (an_group w).reversible.toProbeSum.total s d
    obtain ⟨W,scan⟩ := op_batch_exists w (count_add w hs hd sd) (rc_null am_refl) hk
    exact ⟨first,⟨s,F,W,zq,sd,scan,(all q s F W band.1 band.2.2 zq sd scan).mpr am_refl⟩,all⟩
  intro t s F W ht tl zt sd scan
  have hF := count_add w (count_mul w hz ht zt) hd sd
  have joint := op_crowd_join w prod primes pp (op_batch_live w hF (rc_null am_refl) scan).2.1
  constructor
  · exact fun hit => ((row h square).2 t s F W ht
      (op_limit_strict w ht hp.1 tl lp) zt sd scan).mp (joint.mp hit p h sp square)
  intro tq
  apply joint.mpr
  intro r b sr rr
  obtain ⟨hr,lr,one⟩ := marks r sr
  exact ((one b rr).2 t s F W ht (op_limit_strict w ht hr.1 tl lr) zt sd scan).mpr tq

#print axioms op_many_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
