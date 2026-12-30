import RHSilenceRecovery
import RHCornerCriterion
import RHCornerExample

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

/-- The solution supplies all the new conditions at its first unit. -/
theorem silence_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (¬ ∀ x y, Q x y → Q x x) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,miss,tests⟩ := corner_needed s
  obtain ⟨_,_,rest⟩ := silence_recover ⟨r,ee,tests⟩
  exact ⟨r,ee,miss,rest⟩

/-- Same alternatives, with only the silent direction of e
    specified and no choice of scale on that direction. -/
theorem silence_classify (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (((∀ x y, Q x y → Q x x) ∧
      ∃ f o d, Q f f ∧ (∀ t, ¬ Q o t) ∧ ¬ Q e f ∧ Q d e ∧ Q d f ∧
      (∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d) ∧
      (∀ x y, Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f))) ∧
      ¬ ∃ i K L, rax_solution Q i K L) ∨
    ((∃ x y, Q x y ∧ ¬ Q x x) ∧ (∃ K L, rax_solution Q e K L)) :=
  corner_classify (silence_supply (silence_mutual h))

/-- The exception persists under the exact equality on readings. -/
theorem silence_example :
    ∃ (Q : Bool × Bool → Bool × Bool → Prop) (e : Bool × Bool),
    ((∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) ∧
    (∀ x k, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q x x) ∧
    (¬ ∃ i K L, rax_solution Q i K L) ∧ ¬ Concise.ContactInput.datum Q := by
  obtain ⟨Q,e,h,point,loops,_,bad,no⟩ := corner_example
  exact ⟨Q,e,silence_recover h,point,loops,bad,no⟩

#print axioms silence_needed
#print axioms silence_classify
#print axioms silence_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
