import RHLiveInputs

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


/-- Only a self-contact, a live point missing itself, returns,
    common readings and equality of the two orders of evaluation. -/
theorem live_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) :=
  ⟨live_needed,fun h => normalize_criterion.mpr (live_inputs h)⟩

theorem live_equiv :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) ↔
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) :=
  normalize_criterion.symm.trans live_criterion

theorem live_marked :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, T x y ∧ ¬ T x x) ∧
    (∀ k t x, T k t → ∃ v, ReturnedCell T k x v) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v) :=
  normalize_mark.trans (and_congr Iff.rfl (and_congr Iff.rfl live_equiv))

/-- The archived condition includes its own sign and naming conventions. -/
theorem live_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, T x y ∧ ¬ T x x) ∧
    (∀ k t x, T k t → ∃ v, ReturnedCell T k x v) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v) :=
  hs_exact_criterion.trans (exists_congr (fun _ => live_marked))


/-- The earlier local check at every live direction follows from
    the selected solution. It is not used in the forward input. -/
theorem live_recover (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ k s, Q k s → ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) := by
  have sol := normalize_criterion.mpr (live_inputs h)
  have same := (exact_needed sol).2.2.2.1
  obtain ⟨sym,p⟩ := echo_contact.mpr (live_supply h).1
  exact ⟨fun _ _ ks => probe_local sym p same ks,same⟩

#print axioms live_criterion
#print axioms live_equiv
#print axioms live_marked
#print axioms live_datum
#print axioms live_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
