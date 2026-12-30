import RHPolarSelection
import OddReading
import OddJoint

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

/-- A witness, realizability of the readings, the odd comparison and
    its scalar equation, the cross-norm obstruction, and the additional
    refinement condition, all on the same recovered relation and unit. -/
def OddResult (Q : X → X → Prop) (e o : X) : Prop :=
  OddExample Q e o ∧
  (∀ {a b c d z : X}, Aligned Q e z → (¬ SameRow Q z o) →
    Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
    (¬ SameRow Q a d) → (¬ SameRow Q b c) →
    ∃ u h v t, SwapStart Q e o z a b c d u h v ∧
      SwapShape Q e o z u h v t ∧ ¬ SameRow Q t o) ∧
  (∀ {n z : X}, Aligned Q e z → Aligned Q e n → ∀ U H V G A B C D,
    ∃ I J K L R T W Y, PairAdvance Q e o z n U H V G A B C D I J K L R T W Y) ∧
  (∀ {a b c d n z : X}, Aligned Q e z → (¬ SameRow Q z o) →
    Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
    (¬ SameRow Q a d) → (¬ SameRow Q b c) → Aligned Q e n →
    (EveryOddTrace Q e o z a b c d n ↔ OddComparison Q e o z a b c d n)) ∧
  (∀ {a b c d l n z : X}, Aligned Q e z → (¬ SameRow Q z o) →
    Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
    (¬ SameRow Q a d) → (¬ SameRow Q b c) → Aligned Q e n → IntrinsicSum Q e z l →
    (OddComparison Q e o z a b c d n ↔ IntrinsicSum Q n l o)) ∧
  (∀ {a b c d m n z : X}, Aligned Q e z → (¬ SameRow Q z o) →
    Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
    (¬ SameRow Q a d) → (¬ SameRow Q b c) → Aligned Q e n → Aligned Q e m →
    OddComparison Q e o z a b c d n → OddComparison Q e o z a b c d m → SameRow Q n m) ∧
  (∀ {i n q : X}, Turn Q e o i → Gaussian Q e o i q → (¬ SameRow Q q o) →
    NormAt Q e o q n →
    ∃ s c z, Aligned Q e s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      Aligned Q e z ∧ (¬ SameRow Q z o) ∧
      ∀ a b r t, Aligned Q e a → Aligned Q e b → Aligned Q e r → Aligned Q e t →
        (¬ SameRow Q a t) → (¬ SameRow Q b r) → OddComparison Q e o z a b r t n) ∧
  (∀ {i q z : X}, Turn Q e o i → Gaussian Q e o i q → (¬ SameRow Q q o) →
    (¬ LatticeUnit Q e o i q) → Aligned Q e z → (¬ SameRow Q z o) →
    (PrimeEquation Q e o i q ↔ RefineFlux Q e o i q z))

/-- At every allowed unit the same selected solution records all the
    constructions and comparisons. Establish the results before recording. -/
theorem odd_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      OddResult Q e o ∧ hs_member K L (OddResult Q e o) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have result : OddResult Q e o :=
    ⟨odd_example w,odd_start w,odd_advance w,odd_read_iff w,odd_comparison w,
      odd_joint w,odd_root w,odd_refine w⟩
  exact ⟨o,_,_,ra_origin w,sol,result,(hs_member_rule sol _).mp result⟩

#print axioms OddResult
#print axioms odd_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
