import AbcReturnEscape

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

/-- Full outputs meet every attainable test through a chosen cutoff.
    The final three identifications ask for one output per index. -/
def AbcReturnLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n, AbcFullReturn Q e o n ↔
    ∃ x a, rc_count Q e o x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n) ∧
  (∀ d, TurnRoot Q e o d ↔ ∃ n, AbcFullReturn Q e o n ∧ CountDvd Q e o d n) ∧
  (∀ a b, rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) → (¬ SameRow Q b o) →
    TurnRoot Q e o a → TurnRoot Q e o b →
    ∃ n, AbcFullReturn Q e o n ∧ CountDvd Q e o a n ∧ CountDvd Q e o b n) ∧
  (∀ h m, rc_count Q e o h → AbcFullReturn Q e o m →
    ∃ n, AbcFullReturn Q e o n ∧ CountDvd Q e o m n ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d h →
        (CountDvd Q e o d n ↔ TurnRoot Q e o d)) ∧
  (∀ h, rc_count Q e o h → ∃ n, AbcFullReturn Q e o n ∧
    ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d h →
      (CountDvd Q e o d n ↔ TurnRoot Q e o d)) ∧
  (∀ u, rc_count Q e o u → (¬ SameRow Q u o) →
    ∃ g, AbcReturnPart Q e o u g ∧ (¬ SameRow Q g o) ∧
      (∀ t, AbcReturnPart Q e o u t → SameRow Q g t) ∧
      ∀ n, AbcFullReturn Q e o n → (CountDvd Q e o g n ↔ CountGCD Q e o u n g)) ∧
  (∀ u v g t, AbcReturnPart Q e o u g → AbcReturnPart Q e o v t →
    CountDvd Q e o u v → CountDvd Q e o g t) ∧
  (∀ h, rc_count Q e o h → ∃ n, AbcFullReturn Q e o n ∧
    ∀ k j, Within Q e o j h → AbcReturnMaximum Q e o k j n) ∧
  (∀ h, rc_count Q e o h →
    ∃ k z c, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ rc_count Q e o z ∧
      Smaller Q e o h z ∧ am_mul Q e o z z c ∧ AbcEarlyHeight Q e o k c ∧ TurnRoot Q e o c) ∧
  (AbcUniform Q e o ↔ AbcReturnSelected Q e o) ∧
  (AbcUniform Q e o ↔ AbcReturnSquares Q e o) ∧
  (AbcUniform Q e o ↔ AbcReturnAll Q e o)

theorem abc_return_laws (w : rw_marked Q e o f M D P) : AbcReturnLaws Q e o :=
  ⟨fun _ => abc_return_read w,fun _ => abc_return_root w,fun _ _ => abc_return_join w,
    fun _ _ => abc_return_extend w,fun _ => abc_return_prefix w,fun _ => abc_return_part w,
    fun _ _ _ _ => abc_return_part_mono w,fun _ => abc_return_finite w,
    fun _ => abc_return_escape w,abc_return_iff w⟩

#print axioms AbcReturnLaws
#print axioms abc_return_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
