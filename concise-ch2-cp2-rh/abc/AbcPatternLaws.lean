import AbcBalance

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

/-- The code determines both degree totals. Fixed patterns cover the
    short descriptions in a rectangle independent of scale and height. -/
def AbcPatternLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ B k l n s u v m, AbcEncoded Q e o B k l n s u v m → AbcPositions Q e o k l m u v) ∧
  (∀ k l m u v i a x y, rc_count Q e o k → AbcPositions Q e o k l m u v →
    AbcPositions Q e o k i a x y → SameRow Q l i → SameRow Q m a →
    SameRow Q u x ∧ SameRow Q v y) ∧
  (∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ N, rpow_at Q e o k k N ∧ ∀ a b c, AbcShort Q e o k a b c ↔
      ∃ l A C E, rc_count Q e o l ∧ rc_count Q e o A ∧ rc_count Q e o C ∧ rc_count Q e o E ∧
        Within Q e o l k ∧ Within Q e o A N ∧ Within Q e o C N ∧ Within Q e o E N ∧
        AbcPattern Q e o k l A C E a b c) ∧
  (∀ l t i x, AbcTriangle Q e o l t → AbcTriangle Q e o i x → SameRow Q l i → SameRow Q t x) ∧
  (∀ k l A C E c, rc_count Q e o k → (¬ SameRow Q k o) →
    AbcPatternHeight Q e o k l A C E c → AbcWide Q e o k l A C E) ∧
  (AbcUniform Q e o ↔ AbcPatternBound Q e o)

theorem abc_pattern_laws (w : rw_marked Q e o f M D P) : AbcPatternLaws Q e o := by
  refine ⟨fun _ _ _ _ _ _ _ _ => abc_encoded_positions,
    fun _ _ _ _ _ _ _ _ _ => abc_positions_unique w,?_,fun _ _ _ _ => abc_triangle_unique w,
    fun _ _ _ _ _ _ => abc_pattern_wide w,abc_pattern_iff w⟩
  intro k hk nk
  obtain ⟨N,kN,_⟩ := abc_power w hk nk hk
  refine ⟨N,kN,?_⟩
  intro a b c
  refine ⟨abc_short_pattern w hk nk kN,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,pat⟩
  exact abc_pattern_short w pat

#print axioms AbcPatternLaws
#print axioms abc_pattern_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
