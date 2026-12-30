import RRProbeChart

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- All scalar complementary pairs, including the two endpoints.
    Tests and counterexamples live together on the same recovered axis. -/
def RRProbeLaws (Q : X → X → Prop) (e o f : X) : Prop :=
  RRProbeCollision Q e o ∧ RRProbeStar Q e o ∧ RRProbeAreaLoss Q e o f ∧
  (∃ m, Aligned Q e m ∧ IntrinsicSum Q m m e ∧ ¬ SameRow Q m o ∧
    am_mul Q e o e m m ∧ hs_cube Q e o e e ∧ Critical Q e o m ∧
    RRShared Q e o m m e e) ∧
  ∀ s t, Aligned Q e s → IntrinsicSum Q s t e →
    RRProbeChart Q e o f s t ∧
    (∀ a b, Aligned Q e a → Aligned Q e b →
      (RRShared Q e o s t a b ↔ ∃ c, am_mul Q e o t a c ∧ am_mul Q e o s b c)) ∧
    (RRShared Q e o s t e e ↔ SameRow Q s t) ∧
    (∀ r, RRMultiplier Q e o s t r ↔ am_mul Q e o r s t) ∧
    (¬ SameRow Q s t →
      ((∃ n, hs_cube Q e o s n ∧ hs_cube Q e o t n) ↔ SixthPair Q e o s t)) ∧
    (∀ d a b z, IntrinsicSum Q t d s → IntrinsicSum Q e e a →
      IntrinsicSum Q a e b → IntrinsicSum Q b z o →
      (am_mul Q e o d d z ↔ SixthPair Q e o s t)) ∧
    ((SameRow Q s o ∧ SameRow Q t e ∧ (¬ ∃ r, RRMultiplier Q e o s t r) ∧
       ∀ a b, Aligned Q e a → Aligned Q e b → (RRShared Q e o s t a b ↔ SameRow Q a o)) ∨
     (¬ SameRow Q s o ∧ ∃ r, RRProbeRatio Q e o s t r))

theorem rr_probe_laws (w : rw_marked Q e o f M D P) : RRProbeLaws Q e o f := by
  refine ⟨rr_probe_six w,rr_probe_star w,rr_probe_area_loss w,rr_probe_half w,?_⟩
  intro s t rs st
  have rt := az_diff_axis w rs am_unit st
  refine ⟨rr_probe_chart w rs st,fun _ _ => rr_probe_cross w rs st,rr_probe_unit w rs st,
    fun _ => rr_multiplier w rs rt,rr_probe_equal_cubes w rs st,
    fun _ _ _ _ => rr_probe_shift w rs st,?_⟩
  rcases ag_classify w s with zero|⟨p,sp⟩
  · have so := (am_is_zero w).mp zero
    exact .inl ⟨so,rr_probe_blank w rs st so⟩
  have live : ¬ SameRow Q s o := fun h => ra_origin w p ((h p).mp sp)
  exact .inr ⟨live,rr_probe_ratio w rs st live⟩

#print axioms RRProbeLaws
#print axioms rr_probe_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

