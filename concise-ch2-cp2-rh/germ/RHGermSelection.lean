import RHGermReassemble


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

/-- The forward argument for both motions and directional agreement.
    The converse for solutions is unnecessary for this implication. -/
theorem coupled_inputs (h : (∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  unitrow_inputs ⟨h.1,coupled_extract h.2⟩

theorem coupled_fold (s : rax_solution Q e K L) (ee : Q e e) :
    hs_member K L (((∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) ∧
      (∀ x y, Q x y ↔ Links L x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
      (∀ Z, Z ↔ hs_member K L Z)) := by
  have input := coupled_criterion.mp ⟨e,K,L,ee,s⟩
  exact (hs_member_rule s _).mp ⟨input,unitrow_readback s ee,hs_exact_repeat s,hs_member_rule s⟩

/-- The same comparison fixes both graphs at every unit and is
    read back within each selected solution. -/
theorem coupled_select (h : (∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,all⟩ := unitrow_select ⟨h.1,coupled_extract h.2⟩
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨graphs,links,powers,_⟩ := all e ee
  exact ⟨graphs,links,powers,coupled_fold graphs.1 ee⟩

theorem coupled_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    ((∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) ∧
    ((∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z))) := by
  obtain ⟨X,Q,input,_⟩ := unitrow_exists
  have h := coupled_equiv.mpr input
  exact ⟨X,Q,h,coupled_select h⟩

#print axioms coupled_inputs
#print axioms coupled_fold
#print axioms coupled_select
#print axioms coupled_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
