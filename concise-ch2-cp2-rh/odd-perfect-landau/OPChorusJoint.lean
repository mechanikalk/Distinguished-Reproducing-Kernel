import OPChorusJointMark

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

variable {S : X → Prop} {F H L U V P' : X}

/-- The selected mark and the product of a positive family with its
    cofactor accept exactly the same shift in the band. The shift
    at that cofactor supplies a batch containing the product square. -/
theorem op_chorus_joint (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F) (fk : am_mul Q e o F k u)
    (uv : Within Q e o u v) (dg : am_mul Q e o d g F) (gk : am_mul Q e o g k j)
    (hg : rc_count Q e o g) (hk : rc_count Q e o k) (hz : rc_count Q e o z)
    (lock : ∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
      CongruentCount Q e o h z p)
    (base : OPBatch Q e o d o j U) (zd : IntrinsicSum Q z d l) (unit : OPBatch Q e o l o j V)
    (lu : Within Q e o L u) (band : OPResidueBand Q e o L q) (hit : OPNestHit Q e o F k v p q)
    (prod : OPRowProduct Q e o S H P') (nH : ¬ SameRow Q H o)
    (all : ∀ r, S r → OPNestHit Q e o F k v r q) :
    ∃ Y, am_mul Q e o P' P' Y ∧ (CountDvd Q e o Y V ↔ SameRow Q q e) ∧
      (∃ s G W, am_mul Q e o z q s ∧ IntrinsicSum Q s d G ∧ OPBatch Q e o G o j W ∧
        CountDvd Q e o Y W) ∧
      (∀ t s G W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
        IntrinsicSum Q s d G → OPBatch Q e o G o j W → (CountDvd Q e o Y W ↔ SameRow Q t q)) ∧
      ∀ h, am_mul Q e o p p h → (CountDvd Q e o h V ↔ SameRow Q q e) ∧
        ∀ t s G W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
          IntrinsicSum Q s d G → OPBatch Q e o G o j W → (CountDvd Q e o h W ↔ SameRow Q t q) := by
  have hP := (op_row_counts w prod).2
  obtain ⟨Y,_,pp⟩ := cd_mul w hP hP
  obtain ⟨test,actual,steps⟩ := op_many_joint w two hz zd unit prod nH pp band
    (fun r sr => op_chorus_joint_mark w two hf fk uv dg gk hg hk hz lock base zd unit lu band (all r sr))
  obtain ⟨hp,lp,read⟩ := op_chorus_joint_mark w two hf fk uv dg gk hg hk hz lock base zd unit lu band hit
  refine ⟨Y,pp,test,actual,steps,?_⟩
  intro h square
  obtain ⟨first,step⟩ := read h square
  refine ⟨first,?_⟩
  intro t s G W ht tl zt sd scan
  exact step t s G W ht (op_limit_strict w ht hp.1 tl lp) zt sd scan

#print axioms op_chorus_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
