import RHOverlapDecision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}


variable {K L : X → X → X → Prop}

/-- All three motion laws and the turn inverse precede selection. -/
theorem overlap_motion (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  exact directional_motion (overlap_forward given)

theorem overlap_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :=
  overlap_reverse (directional_recover s ee)

theorem overlap_exists :
    ∃ (X : Type) (Q : X → X → Prop), (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) := by
  obtain ⟨X,Q,h⟩ := directional_exists
  exact ⟨X,Q,overlap_reverse h⟩

/-- One equation gives both graphs. The last conjunct records the
    same starting statement, including the rule for recording it. -/
theorem overlap_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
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
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := directional_select (overlap_forward given)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  exact ⟨sol,unique,obs,dual,back,powers,
    (hs_member_rule sol _).mp ⟨overlap_recover sol ee,hs_member_rule sol⟩⟩

/-- A normalized example with the complete return statement recorded. -/
theorem overlap_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (C B : X → X → X → Prop),
    Q e e ∧ rax_solution Q e C B ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨X,Q,given⟩ := overlap_exists
  obtain ⟨⟨e,ee⟩,all⟩ := overlap_select given
  obtain ⟨sol,_,_,_,_,_,saved⟩ := all e ee
  exact ⟨X,Q,e,_,_,ee,sol,saved⟩


/-- The two entry equations alone force all positive readings,
    commutation, and the polar test. No decision is used here. -/
theorem entry_consequences (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e, Q e e) ∧
    (∀ S T, SameViews Q S → SameViews Q T → ∀ x y,
      ReadThrough Q T S x y ↔ ReadThrough Q S T x y) ∧
    (∀ e x S a, Q e e → SameViews Q S → Contact.A Q e a →
      (S x a ↔ ∃ T b, SameViews Q T ∧ Contact.A Q e b ∧ Q x b ∧
        ReadThrough Q T T e b ∧ ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ e, Q e e → ∃ f, Q f f ∧ (∀ a, Contact.A Q e a → ¬ Q f a) ∧
      (∀ x, (∀ t, Q f t → Q x t → Contact.Row Q x f) ↔ (∀ a, Contact.A Q e a → ¬ Q x a)) ∧
      (∀ x, (∀ t, Q e t → Q x t → Contact.Row Q x e) ↔ (∀ a, Contact.A Q f a → ¬ Q x a))) := by
  obtain ⟨live,bare,ret⟩ := entries
  obtain ⟨e,_,ee,_⟩ := bare_unit bare live
  have axis := overlap_uniform_of_entry (bare_symmetric bare) ret
  exact ⟨⟨e,ee⟩,fun _ _ s t => overlap_commute axis bare t s,
    fun _ _ _ _ h s ea => overlap_propagate bare ret h s ea,
    fun _ h => overlap_polar_units bare axis h⟩

/-- Which part of the former input remains after the two entry
    equations? Exactly resolution of local incidence on this table. -/
theorem entry_criterion (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a) := by
  obtain ⟨live,bare,ret⟩ := entries
  constructor
  · rintro ⟨e,K,L,ee,s⟩
    exact ((overlap_boundary bare).mp (directional_recover s ee).2.2).2
  intro d
  obtain ⟨⟨e,ee⟩,all⟩ := overlap_select (Q:=Q) ⟨live,bare,overlap_upgrade bare ret d⟩
  exact ⟨e,_,_,ee,(all e ee).1⟩

/-- The missing decisions and entry equations both have an
    unconditional instance and are recorded in that instance. -/
theorem entry_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (C B : X → X → X → Prop),
    Q e e ∧ rax_solution Q e C B ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨X,Q,e,C,B,ee,sol,_⟩ := overlap_closed
  obtain ⟨live,bare,read⟩ := directional_recover sol ee
  obtain ⟨ret,d⟩ := (overlap_boundary bare).mp read
  exact ⟨X,Q,e,C,B,ee,sol,(hs_member_rule sol _).mp
    ⟨⟨live,bare,ret⟩,d,hs_member_rule sol⟩⟩

#print axioms overlap_motion
#print axioms overlap_recover
#print axioms overlap_exists
#print axioms overlap_select
#print axioms overlap_closed
#print axioms entry_consequences
#print axioms entry_criterion
#print axioms entry_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
