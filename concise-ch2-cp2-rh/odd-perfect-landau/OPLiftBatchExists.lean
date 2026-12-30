import OPLiftBatchRead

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

/-- Choose both products before the mark. -/
theorem op_lift_batch_exists (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hk : rc_count Q e o k) :
    ∃ U z g V, OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
      (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
        CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V := by
  have hd := rc_succ (count_one w) two
  obtain ⟨U,base⟩ := op_batch_exists w hd (rc_null am_refl) hk
  obtain ⟨_,hu,nu⟩ := op_batch_live w hd (rc_null am_refl) base
  obtain ⟨z,hz,lock⟩ := op_lock_exists w hu nu
  obtain ⟨g,zd⟩ := (an_group w).reversible.toProbeSum.total z d
  obtain ⟨V,unit⟩ := op_batch_exists w (count_add w hz hd zd) (rc_null am_refl) hk
  exact ⟨U,z,g,V,base,hz,lock,zd,unit⟩

#print axioms op_lift_batch_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
