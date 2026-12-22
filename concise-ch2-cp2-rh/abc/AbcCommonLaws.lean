import AbcCommonLinear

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

/-- The prefix result and the linear obstruction are unconditional.
    The equivalence identifies the exact global question for powers. -/
def AbcCommonLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ (T : X → Prop) u v, rc_count Q e o u → Q u v →
    (AbcCommonColumn Q e o T v ↔
      ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c → CountDvd Q e o c u)) ∧
  (∀ (T : X → Prop) h, rc_count Q e o h →
    ∃ v, AbcCommonColumn Q e o (fun c => T c ∧ Within Q e o c h) v) ∧
  (∀ T : X → Prop, (∃ v, AbcCommonColumn Q e o T v) ↔
    ∃ h, rc_count Q e o h ∧ ∀ v,
      AbcCommonColumn Q e o (fun c => T c ∧ Within Q e o c h) v → AbcCommonColumn Q e o T v) ∧
  (∀ k c, AbcEarlyHeight Q e o k c ↔
    ∃ a b n r l x y, AbcPoint Q e o a b c n r ∧ IntrinsicSum Q k e l ∧
      rpow_at Q e o c k x ∧ rpow_at Q e o r l y ∧ Smaller Q e o y x) ∧
  (∀ k h u v, rc_count Q e o k → rc_count Q e o h → rc_count Q e o u → Q u v →
    ∃ c, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ AbcLinearHeight Q e o k c ∧
      Smaller Q e o h c ∧ ∀ C, AbcImage Q e o c C → ¬ ∃ x, C x ∧ Q x v) ∧
  (∀ k, rc_count Q e o k → ¬ ∃ v, AbcCommonColumn Q e o (AbcLinearHeight Q e o k) v) ∧
  (AbcUniform Q e o ↔ AbcCommonTest Q e o)

theorem abc_common_laws (w : rw_marked Q e o f M D P) : AbcCommonLaws Q e o :=
  ⟨fun _ _ _ => abc_common_column_read w,fun T _ => abc_common_column_prefix w T,
    abc_common_column_stable w,fun _ _ => abc_common_height w,fun _ _ _ _ => abc_common_escape w,
    fun _ => abc_common_linear w,abc_common_test w⟩

#print axioms AbcCommonLaws
#print axioms abc_common_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
