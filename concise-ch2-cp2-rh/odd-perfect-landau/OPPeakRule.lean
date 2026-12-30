import OPBatchCeiling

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

/-- Retain the maximal power A on the full scan. At every other
    position the power there also divides the product of the
    distance to k and the sum with k. -/
def OPPeakRule (Q : X → X → Prop) (e o d p m k a : X) : Prop :=
  ∀ j y b n, rc_count Q e o j → (¬ SameRow Q j o) → Within Q e o j m →
    am_mul Q e o d j y → am_mul Q e o y y b → IntrinsicSum Q b e n →
    OPPrimePart Q e o p n a ∧
    ∀ h s c, rc_count Q e o h → (IntrinsicSum Q k h j ∨ IntrinsicSum Q j h k) →
      IntrinsicSum Q k j s → am_mul Q e o h s c → OPPrimePart Q e o p n c

theorem op_peak_rule (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m)
    (prod : OPBatch Q e o d o m u) (hp : CountPrime Q e o p) (pu : CountDvd Q e o p u) :
    ∃ k x b n i a, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ Within Q e o k m ∧
      am_mul Q e o d k x ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧
      rpow_at Q e o p i a ∧ CountDvd Q e o a n ∧ OPPeakRule Q e o d p m k a := by
  obtain ⟨k,x,b,n,i,a,hk,nk,km,dk,xx,be,pi,an,pn,best⟩ := op_batch_peak w hd hm prod hp pu
  have miss : ¬ CountDvd Q e o p d := by
    intro pd
    have px := cd_trans w pd (show CountDvd Q e o d x from ⟨k,hk,dk⟩)
    obtain ⟨s,hs,ps⟩ := cd_diff w hp.1 (count_one w)
      (cd_trans w px ⟨x,count_mul w hd hk dk,xx⟩) pn be
    exact hp.2.2.1 (factor_one w hp.1 hs ps).1
  refine ⟨k,x,b,n,i,a,hk,nk,km,dk,xx,be,pi,an,?_⟩
  intro j y l t hj nj jm dj yy le
  have part : OPPrimePart Q e o p t a := fun v V => best j y l t v V hj nj jm dj yy le
  exact ⟨part,fun _ _ _ hh gap sum mul => op_peak_distance w hd hp miss hk hj dk dj xx be yy le
    (op_part_trans part (op_part_dvd w an)) hh gap sum mul⟩

#print axioms OPPeakRule
#print axioms op_peak_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
