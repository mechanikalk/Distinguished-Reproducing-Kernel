import AbcRepeat
import AbcExcess
import AbcLinear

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

def AbcRadicalLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ n, rc_count Q e o n → (¬ SameRow Q n o) →
    (∃ r, AbcRadical Q e o n r) ∧
    (∀ r, AbcRadical Q e o n r ↔ AbcIndicator Q e o n r) ∧
    ∀ r, AbcRadical Q e o n r →
      (∀ m s, AbcRadical Q e o m s → SameRow Q n m → SameRow Q r s) ∧
      (∀ k x, rpow_at Q e o r k x → (AbcCap Q e o n k ↔ CountDvd Q e o n x)) ∧
      ∃ u, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ am_mul Q e o r u n ∧
        (∀ v, am_mul Q e o r v n → SameRow Q u v) ∧
        ∀ p i j, CountPrime Q e o p → CountMultiplicity Q e o p n i →
          CountMultiplicity Q e o p u j →
          (CountDvd Q e o p n → IntrinsicSum Q j e i) ∧
          ((¬ CountDvd Q e o p n) → SameRow Q j o ∧ SameRow Q i o)

theorem abc_radical_laws (w : rw_marked Q e o f M D P) : AbcRadicalLaws Q e o := by
  intro n hn nn
  refine ⟨abc_radical_exists w hn nn,fun _ => abc_radical_iff w hn nn,?_⟩
  intro r rad
  exact ⟨fun _ _ => abc_radical_unique w rad,fun _ _ => abc_cap_iff w hn nn rad,
    abc_repeat w hn nn rad⟩

def AbcPointLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a b, rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) → (¬ SameRow Q b o) →
    CountCoprime Q e o a b → ∃ c n r, AbcPoint Q e o a b c n r) ∧
  (∀ a k, rc_count Q e o a → (¬ SameRow Q a o) → rc_count Q e o k →
    ∃ x, rpow_at Q e o a k x ∧ rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
      ∀ y, rpow_at Q e o a k y → SameRow Q x y) ∧
  ∀ a b c n r, AbcPoint Q e o a b c n r →
    (∀ x y d m s, AbcPoint Q e o x y d m s → SameRow Q a x → SameRow Q b y →
      SameRow Q c d ∧ SameRow Q n m ∧ SameRow Q r s) ∧
    (∀ k d, rc_count Q e o k → rc_count Q e o d → (¬ SameRow Q d o) →
      ∃ x y z, AbcReading Q e o c r k d x y z ∧ rc_count Q e o x ∧ rc_count Q e o y ∧
        rc_count Q e o z ∧ (¬ SameRow Q x o) ∧ (¬ SameRow Q y o) ∧ (¬ SameRow Q z o) ∧
        ∀ i j h, AbcReading Q e o c r k d i j h → SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z h) ∧
    (∀ d, IntrinsicSum Q e e d → AbcCap Q e o n d → Within Q e o c r) ∧
    (∀ d t, IntrinsicSum Q e e d → IntrinsicSum Q d e t → Smaller Q e o r c →
      ∃ p j m, CountPrime Q e o p ∧ CountMultiplicity Q e o p n j ∧
        Within Q e o t j ∧ rpow_at Q e o p t m ∧ CountDvd Q e o m n) ∧
    (∀ k l x y, IntrinsicSum Q k e l → rpow_at Q e o c k x → rpow_at Q e o r l y →
      Smaller Q e o y x → Smaller Q e o r c) ∧
    ∀ t u k l x y v s z, am_mul Q e o a b t → am_mul Q e o t c n →
      rc_count Q e o u → am_mul Q e o r u n → IntrinsicSum Q k e l →
      rpow_at Q e o c k x → rpow_at Q e o r l y → rpow_at Q e o t k v →
      rpow_at Q e o u k s → am_mul Q e o r v z →
      (Smaller Q e o y x ↔ Smaller Q e o z s)

theorem abc_point_laws (w : rw_marked Q e o f M D P) : AbcPointLaws Q e o := by
  refine ⟨fun _ _ => abc_point_exists w,fun _ _ => abc_power w,?_⟩
  intro a b c n r point
  exact ⟨fun _ _ _ _ _ => abc_point_unique w point,fun _ _ => abc_reading_exists w point,
    fun _ => abc_cubefree w point,fun _ _ => abc_exception w point,
    fun _ _ _ _ => abc_power_exception w point,
    fun _ _ _ _ _ _ _ _ _ => abc_repeat_test w point⟩

#print axioms AbcRadicalLaws
#print axioms abc_radical_laws
#print axioms AbcPointLaws
#print axioms abc_point_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
