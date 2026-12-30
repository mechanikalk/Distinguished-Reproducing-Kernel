import OPLiftBatchExists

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

/-- Every mark beyond the upper input has one original row
    and a cofactor read by the same pair of products. -/
theorem op_lift_batch_all (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hk : rc_count Q e o k) (dk : am_mul Q e o d k u) :
    ∃ U z g V, OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
      (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
        CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V ∧
    ∀ p h, CountPrime Q e o p → Smaller Q e o u p → am_mul Q e o p p h → CountDvd Q e o p U →
    ∃ j x a n q, OPResidueBand Q e o k j ∧ am_mul Q e o d j x ∧ am_mul Q e o x x a ∧
      IntrinsicSum Q a e n ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
    CountDvd Q e o p V ∧ (¬ CountDvd Q e o h U) ∧ Smaller Q e o q p ∧
    (CountDvd Q e o h V ↔ SameRow Q q e) ∧ (CountDvd Q e o h V ↔ CountPrime Q e o n) ∧
    ∀ t s F W i j' b, rc_count Q e o t → am_mul Q e o z t s → IntrinsicSum Q s d F →
      OPBatch Q e o F o k W → am_mul Q e o t U i → am_mul Q e o t V j' → IntrinsicSum Q U j' b →
      CountDvd Q e o p W ∧ (CountDvd Q e o h W ↔ CongruentCount Q e o h b i) ∧
      (CongruentCount Q e o h b i ↔ CongruentCount Q e o p t q) ∧
      (Smaller Q e o t p → (CongruentCount Q e o h b i ↔ SameRow Q t q)) := by
  obtain ⟨U,z,g,V,base,hz,lock,zd,unit⟩ := op_lift_batch_exists w two hk
  refine ⟨U,z,g,V,base,hz,lock,zd,unit,?_⟩
  intro p h hp up pp pu
  obtain ⟨j,r,x,a,n,band,dr,ox,xx,ae,q,hq,pq⟩ :=
    op_batch_hit w (rc_succ (count_one w) two) (rc_null am_refl) base hp pu
  have dj := am_move w dr am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w ox))
  exact ⟨j,x,a,n,q,band,dj,xx,ae,hq,pq,op_lift_batch_read w two dk base hz zd unit hp up pp
    (lock p h hp pu pp) band dj xx ae hq pq⟩

#print axioms op_lift_batch_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
