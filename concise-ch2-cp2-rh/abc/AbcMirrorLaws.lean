import AbcMirrorFailed
import AbcMirrorShort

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

/-- The same quarter-turn square supplies a strict ratio gain and
    the fourth-power descent. One such image per selected original
    height suffices in both uniform tests. -/
def AbcMirrorLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a b c n r, AbcPoint Q e o a b c n r → (¬ SameRow Q a b) →
    ∃ K s, AbcMirrorImage Q e o a b c r K s) ∧
  (∀ a b c r K s A B C R L S, AbcMirrorImage Q e o a b c r K s →
    AbcMirrorImage Q e o A B C R L S → SameRow Q a A → SameRow Q b B →
    SameRow Q K L ∧ SameRow Q s S) ∧
  (∀ a b c n r K s, AbcPoint Q e o a b c n r → AbcMirrorImage Q e o a b c r K s →
    AbcMirrorImage Q e o b a c r K s ∧
    (∀ x y, am_mul Q e o c s x → am_mul Q e o r K y → Smaller Q e o x y) ∧
    ∀ k p d U V, AbcMirrorIndex Q e k p → rc_count Q e o d → (¬ SameRow Q d o) →
      am_mul Q e o d d U → am_mul Q e o U U V →
      AbcEstimate Q e o K s p V → AbcEstimate Q e o c r k d) ∧
  AbcMirrorTransfer Q e o ∧
  (∀ k c, AbcEarlyHeight Q e o k c → ∃ K, AbcMirrorChoice Q e o k c K) ∧
  (∀ k p c K, rc_count Q e o p → AbcMirrorIndex Q e k p →
    AbcMirrorChoice Q e o k c K → AbcTriPick Q e o p K) ∧
  AbcMirrorBound Q e o ∧
  (∀ k Y x c C u v, AbcMirrorPass Q e o k Y x → AbcEarlyHeight Q e o k c →
    Within Q e o c Y → am_mul Q e o c c C → IntrinsicSum Q x x u →
    IntrinsicSum Q u u v → Smaller Q e o C v) ∧
  (AbcUniform Q e o ↔ AbcMirrorCommon Q e o) ∧
  (AbcUniform Q e o ↔ AbcMirrorShort Q e o)

theorem abc_mirror_laws (w : rw_marked Q e o f M D P) : AbcMirrorLaws Q e o := by
  refine ⟨fun _ _ _ _ _ => abc_mirror_construct w,fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    abc_mirror_unique w,?_,abc_mirror_transfer w,fun _ _ => abc_mirror_choice w,
    fun _ _ _ _ => abc_mirror_pick w,abc_mirror_bound w,
    fun _ _ _ _ _ _ _ => abc_mirror_floor w,
    ⟨abc_mirror_common w,fun common => abc_mirror_uniform w (abc_mirror_short w common)⟩,
    ⟨fun all => abc_mirror_short w (abc_mirror_common w all),abc_mirror_uniform w⟩⟩
  intro a b c n r K s point image
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  exact ⟨abc_mirror_swap w point.2.1 image,fun _ _ => abc_mirror_gain w hc hr nr image,
    fun _ _ _ _ _ => abc_mirror_descent w point image⟩

#print axioms AbcMirrorLaws
#print axioms abc_mirror_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
