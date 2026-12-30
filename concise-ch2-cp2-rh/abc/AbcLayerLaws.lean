import AbcLayerNine
import AbcLayerTest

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

/-- The exact prime-power law and its simultaneous version, the
    power cutoff, the forced family, its upper bounds, a nonempty
    instance and the remaining comparison. -/
def AbcLayerLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ j Y x p n s t u a b, rc_count Q e o j → rc_count Q e o Y → AbcFirstInput Q e o j Y x →
    CountPrime Q e o p → rc_count Q e o n → IntrinsicSum Q n e s →
    IntrinsicSum Q n n t → IntrinsicSum Q t e u → rpow_at Q e o p s a → rpow_at Q e o p u b →
    (CountDvd Q e o a x ↔ ∃ c, rc_count Q e o c ∧ Within Q e o c Y ∧
      AbcEarlyHeight Q e o j c ∧ CountDvd Q e o b c)) ∧
  (∀ j Y x a, rc_count Q e o j → rc_count Q e o Y → AbcFirstInput Q e o j Y x →
    rc_count Q e o a → (¬ SameRow Q a o) → (CountDvd Q e o a x ↔ AbcLayerRead Q e o j Y a)) ∧
  (∀ j V Y n s t u W x b a, rc_count Q e o j → rc_count Q e o V → rc_count Q e o Y →
    rc_count Q e o n → IntrinsicSum Q n e s → IntrinsicSum Q n n t →
    IntrinsicSum Q t e u → rpow_at Q e o V u W → Within Q e o Y W →
    AbcFirstInput Q e o j Y x → rc_count Q e o b → rpow_at Q e o b s a → CountDvd Q e o a x →
    (∀ p, CountPrime Q e o p → CountDvd Q e o p b → CongruentCount Q e o V p e) →
    SameRow Q b e) ∧
  AbcLayerForce Q e o ∧ AbcLayerSize Q e o ∧ AbcLayerNine Q e o ∧
  (AbcUniform Q e o ↔ AbcLayerSmall Q e o)

theorem abc_layer_laws (w : rw_marked Q e o f M D P) : AbcLayerLaws Q e o :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => abc_layer_power w,fun _ _ _ _ => abc_layer_read w,
    fun _ _ _ _ _ _ _ _ _ _ _ => abc_layer_prefix w,
    abc_layer_force w,abc_layer_size w,abc_layer_nine w,⟨abc_layer_small w,abc_layer_uniform w⟩⟩

#print axioms AbcLayerLaws
#print axioms abc_layer_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
