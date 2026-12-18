import RHEchoTests

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- This is a characterization of the normalized solution.
    It keeps the unresolved tests on mixed readings explicit. -/
theorem echo_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    ∃ f o, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    (∀ x t, Contact.A Q e t → Q x t → ∃ v, PathTurn Q f e x v) ∧
    (∀ k x a u v t, Q k e → Contact.A Q f t → Q k t → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  ⟨echo_needed,fun h => normalize_criterion.mpr (echo_inputs h)⟩

theorem echo_equiv :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    ∃ f o, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    (∀ x t, Contact.A Q e t → Q x t → ∃ v, PathTurn Q f e x v) ∧
    (∀ k x a u v t, Q k e → Contact.A Q f t → Q k t → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  normalize_criterion.symm.trans echo_criterion

theorem echo_marked :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, T k x ↔ EchoContact T k x) ∧ T e e ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨ ∀ t, Contact.A T k t → ¬ T x t) ∧
    (∀ a b, ¬ Contact.A T a b → ∃ t, T a t ∧ T b t) ∧
    ∃ f o, T f f ∧ (∀ t, ¬ T o t) ∧ (∀ b, Contact.A T f b → ¬ T e b) ∧
    (∀ i j, Contact.Agree T e i j → Contact.Agree T f i j → Contact.Row T i j) ∧
    (∀ x t, Contact.A T e t → T x t → ∃ v, PathTurn T f e x v) ∧
    (∀ k x a u v t, T k e → Contact.A T f t → T k t → Contact.A T e a →
      Contact.Agree T k x a → LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v) :=
  normalize_mark.trans (and_congr Iff.rfl (and_congr Iff.rfl echo_equiv))

/-- The archived condition includes its own sign and naming conventions. -/
theorem echo_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, T k x ↔ EchoContact T k x) ∧ T e e ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨ ∀ t, Contact.A T k t → ¬ T x t) ∧
    (∀ a b, ¬ Contact.A T a b → ∃ t, T a t ∧ T b t) ∧
    ∃ f o, T f f ∧ (∀ t, ¬ T o t) ∧ (∀ b, Contact.A T f b → ¬ T e b) ∧
    (∀ i j, Contact.Agree T e i j → Contact.Agree T f i j → Contact.Row T i j) ∧
    (∀ x t, Contact.A T e t → T x t → ∃ v, PathTurn T f e x v) ∧
    (∀ k x a u v t, T k e → Contact.A T f t → T k t → Contact.A T e a →
      Contact.Agree T k x a → LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v) :=
  hs_exact_criterion.trans (exists_congr (fun _ => echo_marked))

#print axioms echo_criterion
#print axioms echo_equiv
#print axioms echo_marked
#print axioms echo_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
