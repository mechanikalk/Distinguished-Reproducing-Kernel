import RHPolarLocal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

/-- Return on axis squares supplies all three motion results. -/
theorem polar_local_motion (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  obtain ⟨entries,rows⟩ := polar_local given
  exact pencil_motion (polar_forward entries rows)

/-- Repopulate the exact axis test from an arbitrary selected solution. -/
theorem polar_recover {K L : X → X → X → Prop} (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) := by
  obtain ⟨entries,rows⟩ := polar_reverse (pencil_recover s ee)
  exact polar_extend entries rows

/-- Both faces, uniqueness, duality, the exponent, and the original
    axis condition with the rule recording it in the solution. -/
theorem polar_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) ∧
    (∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y, ∃ z, value x y z ∧ ∀ w, value x y w → Contact.Row Q z w) ∧
    (∀ x, ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x)) ∧
    (∀ x, ∃ z, Contact.A Q e z ∧ Contact.Agree Q e x z) ∧
    (∀ x y, (∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x)) ∧
    ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨entries,rows⟩ := polar_local given
  obtain ⟨mark,all⟩ := pencil_select (polar_forward entries rows)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  have localTest := polar_recover sol ee
  obtain ⟨again,support⟩ := polar_local localTest
  exact ⟨sol,unique,obs,dual,back,powers,(hs_member_rule sol _).mp
    ⟨localTest,support,polar_values again support,hs_member_rule sol⟩⟩

/-- For every table satisfying the weaker equations, row inhabitation
    is the exact logical condition for the existence of a solution. -/
theorem polar_criterion (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) ↔ ∃ e C B, Q e e ∧ rax_solution Q e C B := by
  constructor
  · intro rows
    obtain ⟨⟨e,ee⟩,all⟩ := pencil_select (polar_forward entries rows)
    exact ⟨e,_,_,ee,(all e ee).1⟩
  rintro ⟨e,C,B,ee,s⟩
  exact (polar_reverse (pencil_recover s ee)).2

/-- Existence with the test, the projections and the recording rule
    proved and recorded for this example. -/
theorem polar_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (C B : X → X → X → Prop),
    Q e e ∧ rax_solution Q e C B ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) ∧
    (∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y, ∃ z, value x y z ∧ ∀ w, value x y w → Contact.Row Q z w) ∧
    (∀ x, ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x)) ∧
    (∀ x, ∃ z, Contact.A Q e z ∧ Contact.Agree Q e x z) ∧
    (∀ x y, (∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x)) ∧
    ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨X,Q,h⟩ := pencil_exists
  obtain ⟨⟨e,ee⟩,all⟩ := polar_select (polar_local_iff.mpr h)
  obtain ⟨sol,_,_,_,_,_,saved⟩ := all e ee
  exact ⟨X,Q,e,_,_,ee,sol,saved⟩

#print axioms polar_local_motion
#print axioms polar_recover
#print axioms polar_select
#print axioms polar_criterion
#print axioms polar_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
