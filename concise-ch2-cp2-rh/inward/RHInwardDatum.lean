import RHInwardCriterion
import RHInwardDirection
import RHIncidenceClosure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The archived naming and sign conventions stay separate from
    the comparison test. Either sign can be read at the same mark. -/
theorem inward_mark :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → ReachesUnit T e x) ∧
    (∀ k x t o, T k t → Contact.A T k x → (∀ i, ¬ T o i) →
      PathMatch T e k x k o → ∀ i, ¬ T x i) ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v) := by
  refine incidence_mark.trans ?_
  exact and_congr Iff.rfl (and_congr Iff.rfl inward_tests)

/-- No frame, transformation, scalar or table is quantified on
    the right. All point comparisons refer to the given Q. -/
theorem inward_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → ReachesUnit T e x) ∧
    (∀ k x t o, T k t → Contact.A T k x → (∀ i, ¬ T o i) →
      PathMatch T e k x k o → ∀ i, ¬ T x i) ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v) :=
  hs_exact_criterion.trans (exists_congr fun _ => inward_mark)

#print axioms inward_mark
#print axioms inward_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
