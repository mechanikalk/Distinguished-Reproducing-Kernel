import AbcDistinct
import AbcLargeExamples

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

/-- The pointwise prime estimate and the large summand criterion are
    derived outright. Only the last equivalence involves ordinary abc. -/
def AbcDistinctLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ d, rc_count Q e o d → ∃ B, rc_count Q e o B ∧ (¬ SameRow Q B o) ∧
      ∀ n r j z y, rc_count Q e o n → (¬ SameRow Q n o) →
        AbcRadical Q e o n r → CountLength Q e o r j →
        rpow_at Q e o d j z → am_mul Q e o B r y → Within Q e o z y) ∧
  (∀ d k, rc_count Q e o d → (¬ SameRow Q d o) → rc_count Q e o k →
    (∃ B, rc_count Q e o B ∧ (¬ SameRow Q B o) ∧ AbcPerPrime Q e o d k B) ∧
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ AbcLargeTerm Q e o d k H ∧
      ∀ j, rc_count Q e o j → ∃ x u b c n r, AbcRadical Q e o x x ∧ CountLength Q e o x j ∧
        rpow_at Q e o d j u ∧ am_mul Q e o u x b ∧ AbcPoint Q e o e b c n r ∧
        AbcEstimate Q e o c r k H) ∧
  (AbcUniform Q e o ↔ AbcDistinctBound Q e o)

theorem abc_distinct_laws (w : rw_marked Q e o f M D P) : AbcDistinctLaws Q e o := by
  refine ⟨fun _ => abc_distinct_bound w,?_,abc_distinct_iff w⟩
  intro d k hd nd hk
  obtain ⟨H,hH,nH,all⟩ := abc_large_term w hd nd hk
  exact ⟨abc_per_prime w hd nd hk,H,hH,nH,all,fun _ => abc_large_examples w hd nd all⟩

#print axioms AbcDistinctLaws
#print axioms abc_distinct_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
