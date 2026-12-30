import RHTableRectangle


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


theorem table_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) :=
  ⟨table_necessary,fun h => normalize_criterion.mpr (table_inputs h)⟩

theorem table_equiv :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) :=
  normalize_criterion.symm.trans table_criterion

theorem table_marked :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ f i, T f i → (∀ t, Contact.A T e t → ¬ T f t) →
    ∀ d k t p s q x y, T d e → T k e →
      Contact.Agree T f t p → Contact.Agree T f s q → Contact.Agree T f x y →
      Contact.Agree T e t s → Contact.Agree T e p q →
      Contact.Match T d t e x → Contact.Match T d s k x →
      (Contact.Match T d p e y ↔ Contact.Match T d q k y) :=
  normalize_mark.trans (and_congr Iff.rfl (and_congr Iff.rfl table_equiv))

/-- The archived condition includes its own sign and naming conventions. -/
theorem table_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ f i, T f i → (∀ t, Contact.A T e t → ¬ T f t) →
    ∀ d k t p s q x y, T d e → T k e →
      Contact.Agree T f t p → Contact.Agree T f s q → Contact.Agree T f x y →
      Contact.Agree T e t s → Contact.Agree T e p q →
      Contact.Match T d t e x → Contact.Match T d s k x →
      (Contact.Match T d p e y ↔ Contact.Match T d q k y) :=
  hs_exact_criterion.trans (exists_congr (fun _ => table_marked))

#print axioms table_criterion
#print axioms table_equiv
#print axioms table_marked
#print axioms table_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
