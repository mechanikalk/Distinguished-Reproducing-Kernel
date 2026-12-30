import AbcWindowProject
import AbcWindowEarly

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

/-- The common return, the full gcd split, and the first base
    are supplied independently of either open exclusion. -/
def AbcWindowLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ H, rc_count Q e o H → ∃ t, AbcWindow Q e o H t) ∧
  (∀ H t s, AbcWindow Q e o H t → rc_count Q e o s → (¬ SameRow Q s o) →
    ∃ x y, rpow_at Q e o s t x ∧ rc_count Q e o y ∧ IntrinsicSum Q e y x ∧
      ∀ n, rc_count Q e o n → (¬ SameRow Q n o) → Within Q e o n H →
        (∀ u, am_mul Q e o x x u → CongruentCount Q e o n u x) ∧
        (∃ A B, CountGCD Q e o x n A ∧ CountGCD Q e o y n B ∧ AbcWindowParts Q e o n s A B ∧
          ∀ a b, AbcWindowParts Q e o n s a b → SameRow Q A a ∧ SameRow Q B b) ∧
        ∀ A B, CountGCD Q e o x n A → CountGCD Q e o y n B → AbcWindowParts Q e o n s A B) ∧
  (∀ H t a b c n r, AbcWindow Q e o H t → AbcPoint Q e o a b c n r → Within Q e o c H →
    AbcWindowHit Q e o t a b c r ∧
      ∀ s, rc_count Q e o s → (AbcWindowHit Q e o t a b c s ↔ CountDvd Q e o r s)) ∧
  (∀ H J t u a b c s, AbcWindow Q e o H t → AbcWindow Q e o J u →
    rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) → (¬ SameRow Q b o) →
    IntrinsicSum Q a b c → Within Q e o c H → Within Q e o c J → rc_count Q e o s →
    (AbcWindowHit Q e o t a b c s ↔ AbcWindowHit Q e o u a b c s)) ∧
  (∀ H t a b c s j, rc_count Q e o a → rc_count Q e o b →
    (¬ SameRow Q a o) → (¬ SameRow Q b o) → IntrinsicSum Q a b c →
    rc_count Q e o s → (¬ SameRow Q j o) → AbcWindowHit Q e o j a b c s →
    AbcWindow Q e o H t → Within Q e o c H → AbcWindowHit Q e o t a b c s) ∧
  (∀ k, rc_count Q e o k →
    ∃ b c s z, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q e b c ∧
      rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ am_mul Q e o k s z ∧ Smaller Q e o z c ∧
      ∀ H t, Within Q e o c H → AbcWindow Q e o H t → AbcWindowHit Q e o t e b c s) ∧
  (AbcUniform Q e o ↔ AbcWindowTest Q e o) ∧ (AbcUniform Q e o ↔ AbcWindowExclusion Q e o)

theorem abc_window_laws (w : rw_marked Q e o f M D P) : AbcWindowLaws Q e o :=
  ⟨fun _ => abc_window_clock w,fun _ _ _ => abc_window_project w,
    fun _ _ _ _ _ _ _ => abc_window_first w,fun _ _ _ _ _ _ _ _ => abc_window_stable w,
    fun _ _ _ _ _ _ _ => abc_window_early w,fun _ => abc_window_linear w,
    abc_window_iff w,abc_window_exclusion w⟩

#print axioms AbcWindowLaws
#print axioms abc_window_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
