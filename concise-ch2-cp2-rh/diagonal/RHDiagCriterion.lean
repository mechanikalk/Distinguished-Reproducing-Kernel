import RHDiagNeeded
import RHNormalizeCriterion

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

/-- The right side uses contact, directions, path comparison and
    geometric readings alone. No shift, rotation or field occurs. -/
theorem diag_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) :=
  ⟨diag_needed,fun h => normalize_criterion.mpr (diag_inputs h)⟩

theorem diag_equiv :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) :=
  normalize_criterion.symm.trans diag_criterion

theorem diag_marked :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, T k x ↔ EchoContact T k x) ∧ T e e ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨ ∀ t, Contact.A T k t → ¬ T x t) ∧
    (∀ a b, ¬ Contact.A T a b → ∃ t, T a t ∧ T b t) ∧
    (∀ a b u v, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a b u → ContactPath T e b a v → Contact.Row T u v) ∧
    ∃ f o d c, T f f ∧ (∀ t, ¬ T o t) ∧ (∀ b, Contact.A T f b → ¬ T e b) ∧
    (∀ i j, Contact.Agree T e i j → Contact.Agree T f i j → Contact.Row T i j) ∧
    T d e ∧ T d f ∧ T c e ∧ (∀ t, Contact.A T d t → ¬ T c t) ∧
    (∀ k a b, T k e → CrossReading T e f k e a b → CrossReading T e f d e a b) ∧
    (∀ a b z u v, CrossReading T e f d a b z → CrossReading T e f d e a u →
      CrossReading T e f d e z v → CrossReading T e f d u b v) :=
  normalize_mark.trans (and_congr Iff.rfl (and_congr Iff.rfl diag_equiv))

/-- The archived condition includes its own sign and naming conventions. -/
theorem diag_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, T k x ↔ EchoContact T k x) ∧ T e e ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨ ∀ t, Contact.A T k t → ¬ T x t) ∧
    (∀ a b, ¬ Contact.A T a b → ∃ t, T a t ∧ T b t) ∧
    (∀ a b u v, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a b u → ContactPath T e b a v → Contact.Row T u v) ∧
    ∃ f o d c, T f f ∧ (∀ t, ¬ T o t) ∧ (∀ b, Contact.A T f b → ¬ T e b) ∧
    (∀ i j, Contact.Agree T e i j → Contact.Agree T f i j → Contact.Row T i j) ∧
    T d e ∧ T d f ∧ T c e ∧ (∀ t, Contact.A T d t → ¬ T c t) ∧
    (∀ k a b, T k e → CrossReading T e f k e a b → CrossReading T e f d e a b) ∧
    (∀ a b z u v, CrossReading T e f d a b z → CrossReading T e f d e a u →
      CrossReading T e f d e z v → CrossReading T e f d u b v) :=
  hs_exact_criterion.trans (exists_congr (fun _ => diag_marked))

#print axioms diag_criterion
#print axioms diag_equiv
#print axioms diag_marked
#print axioms diag_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
