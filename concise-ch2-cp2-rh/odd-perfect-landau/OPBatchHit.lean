import OPBatchInclude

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

/-- Conversely, locate a prime divisor at an index in the same scan. -/
theorem op_batch_hit (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (prod : OPBatch Q e o a b n u)
    (hp : CountPrime Q e o p) (pu : CountDvd Q e o p u) :
    ∃ t r z g h, OPResidueBand Q e o n t ∧ am_mul Q e o a t r ∧ IntrinsicSum Q b r z ∧
      am_mul Q e o z z g ∧ IntrinsicSum Q g e h ∧ CountDvd Q e o p h := by
  refine op_batch_induct prod (fun i v => CountDvd Q e o p v →
    ∃ t r z g h, OPResidueBand Q e o i t ∧ am_mul Q e o a t r ∧ IntrinsicSum Q b r z ∧
      am_mul Q e o z z g ∧ IntrinsicSum Q g e h ∧ CountDvd Q e o p h) ?_ ?_ pu
  · rintro i v _ ve ⟨t,ht,pt⟩
    exact (hp.2.2.1 (factor_one w hp.1 ht (am_move w pt am_refl am_refl ve)).1).elim
  intro i j k x c s v y old ih ij aj bk xx ce sv py
  obtain ⟨hi,hv,_⟩ := op_batch_live w ha hb old
  have hj := rc_succ hi ij
  have hx := count_add w hb (count_mul w ha hj aj) bk
  rcases count_euclid w hp (rc_succ (count_mul w hx hx xx) ce) hv sv py with ps|pv
  · exact ⟨j,k,x,c,s,⟨hj,roc_live w hi ij,o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr am_refl⟩,aj,bk,xx,ce,ps⟩
  obtain ⟨t,r,z,g,h,band,rest⟩ := ih pv
  exact ⟨t,r,z,g,h,((op_band_remove w ij).mp band).1,rest⟩

#print axioms op_batch_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
