import RHCancelBoundary
import RHCancelDatum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Even existence of a strong datum cannot follow from the boxed
    relation alone. This rules out every choice of marks. -/
theorem cancel_obstruction :
    ∃ (X : Type) (Q : X → X → Prop), (∀ x y, Q x y → Q y x) ∧
      (∃ o e, Origin Q o ∧ Q e e) ∧
      (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
      ¬ Concise.ContactInput.datum Q ∧ ¬ ∃ e K L, rax_solution Q e K L := by
  obtain ⟨sym,loop,zero,point,_,_,no,_⟩ := cancel_four
  refine ⟨_,_,sym,⟨_,_,zero,loop⟩,point,?_,no⟩
  intro h
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
  exact no ⟨e,K,L,s⟩

/-- The proofs of the input tests precede the recording step. -/
theorem cancel_record (s : rax_solution Q e K L) (loop : Q e e) :
    hs_member K L ((∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    (let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C : X → X → X → Prop := fun x y a => ∃ z, RawRead Q e y x z ∧ S z e a
    let B : X → X → X → Prop := fun x y b => ∃ z t o, RawRead Q e y x z ∧ Origin Q o ∧
      IntrinsicSum Q z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    ∀ K L : X → X → X → Prop, rax_solution Q e K L ↔
      (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b))) := by
  obtain ⟨point,geo⟩ := cancel_criterion.mp ⟨loop,K,L,s⟩
  exact (hs_member_rule s _).mp ⟨point,geo,(cancel_selection point loop).mp geo⟩

/-- A constructed solution with no free field, unit, name type,
    comparison, or proposition. -/
theorem cancel_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    rax_solution Q e K L ∧ hs_member K L ((∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    (let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C : X → X → X → Prop := fun x y a => ∃ z, RawRead Q e y x z ∧ S z e a
    let B : X → X → X → Prop := fun x y b => ∃ z t o, RawRead Q e y x z ∧ Origin Q o ∧
      IntrinsicSum Q z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    ∀ K L : X → X → X → Prop, rax_solution Q e K L ↔
      (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b))) := by
  obtain ⟨_,_,e,K,L,s,_⟩ := hs_direct_entry
  have pos := (hs_both_inputs s).2
  exact ⟨_,Links L,e,K,L,pos,cancel_record pos (hs_face_order s).2⟩

#print axioms cancel_obstruction
#print axioms cancel_record
#print axioms cancel_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
