import AbcLateTest
import AbcLateNine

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- Identify every sufficiently large degree, determine the
    greatest passing row by finitely many tests, and isolate the
    remaining comparison over cutoffs. -/
def AbcLateLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ d a t r T c u j l, IntrinsicSum Q e e d → rc_count Q e o a → Smaller Q e o e a →
    (¬ CountDvd Q e o d a) → rpow_at Q e o d t r → IntrinsicSum Q r r T →
    rpow_at Q e o a T c → am_mul Q e o a a u → Within Q e o u r →
    rc_count Q e o j → IntrinsicSum Q j e l → Within Q e o T l → AbcEarlyHeight Q e o j c) ∧
  (∀ d Y B t r T U j l W Z x, IntrinsicSum Q e e d → rc_count Q e o Y → (¬ SameRow Q Y o) →
    rc_count Q e o B → (¬ SameRow Q B o) → (¬ CountDvd Q e o d B) →
    rpow_at Q e o d t r → IntrinsicSum Q r r T → am_mul Q e o Y Y U → Smaller Q e o U r →
    rc_count Q e o j → IntrinsicSum Q j e l → Within Q e o T l →
    rpow_at Q e o Y T W → rpow_at Q e o B r Z → AbcFirstInput Q e o j W x →
    (CountDvd Q e o Z x ↔ AbcLateRange Q e o Y B)) ∧
  (∀ d h Y a U, IntrinsicSum Q e e d → rc_count Q e o h → rc_count Q e o Y →
    am_mul Q e o a a U → rc_count Q e o a → (¬ SameRow Q a o) → (¬ CountDvd Q e o d a) →
    Within Q e o a Y → (AbcLayerSequence Q e o d h Y a ↔ AbcLatePass Q e o d h Y U a)) ∧
  (∀ d h Y U a, IntrinsicSum Q e e d → rc_count Q e o h → rc_count Q e o Y →
    rc_count Q e o U → rc_count Q e o a → (¬ SameRow Q a o) →
    (AbcLatePass Q e o d h Y U a ∨ ¬ AbcLatePass Q e o d h Y U a)) ∧
  (∀ d h V Y, IntrinsicSum Q e e d → rc_count Q e o h → rc_count Q e o V →
    (¬ SameRow Q V o) → Within Q e o d V → rc_count Q e o Y → (¬ SameRow Q Y o) →
    (∃ z, AbcLateRow Q e o d h V Y z ∧ AbcLateGood Q e o d h V Y z) ∧
    (∀ z B, AbcLateRow Q e o d h V Y z → rc_count Q e o B → (¬ SameRow Q B o) →
      (CountDvd Q e o B z ↔ AbcLateGood Q e o d h V Y B)) ∧
    (∀ z, Within Q e o Y V → AbcLateRow Q e o d h V Y z → SameRow Q z e)) ∧
  (∀ d h V Y z y, AbcLateRow Q e o d h V Y z → AbcLateRow Q e o d h V Y y → SameRow Q z y) ∧
  AbcLateForce Q e o ∧ AbcLateNine Q e o ∧ (AbcUniform Q e o ↔ AbcLateSmall Q e o)

theorem abc_late_laws (w : rw_marked Q e o f M D P) : AbcLateLaws Q e o :=
  ⟨fun _ _ _ _ _ _ _ _ _ => abc_late_select w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => abc_late_iff w,
    fun _ _ _ _ _ => abc_late_finite w,fun _ _ _ _ _ => abc_late_decide w,
    fun _ _ _ _ two hh hV nV dV hY nY =>
      ⟨abc_late_row w two hh hV nV dV hY nY,
        fun _ _ => abc_late_exact w two hh hV nV dV hY nY,
        fun _ => abc_late_start w two hh hV nV dV hY nY⟩,
    fun _ _ _ _ _ _ => abc_late_unique w,abc_late_force w,abc_late_nine w,
    ⟨abc_late_small w,abc_late_uniform w⟩⟩

#print axioms AbcLateLaws
#print axioms abc_late_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
