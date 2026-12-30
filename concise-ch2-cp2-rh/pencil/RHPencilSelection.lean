import RHPencilReturn
import RHPencilProduct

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
theorem pencil_motion (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  exact overlap_motion (pencil_forward given)

theorem pencil_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a :=
  pencil_reverse (overlap_recover s ee)

theorem pencil_exists :
    ∃ (X : Type) (Q : X → X → Prop), (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨X,Q,h⟩ := overlap_exists
  exact ⟨X,Q,pencil_reverse h⟩

/-- One equation gives both graphs. The last conjunct records the
    same starting statement, including the rule for recording it. -/
theorem pencil_select (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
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
    hs_member C B (((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := overlap_select (pencil_forward given)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  exact ⟨sol,unique,obs,dual,back,powers,
    (hs_member_rule sol _).mp ⟨pencil_recover sol ee,hs_member_rule sol⟩⟩

/-- A normalized example with the complete return statement recorded. -/
theorem pencil_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (C B : X → X → X → Prop),
    Q e e ∧ rax_solution Q e C B ∧
    hs_member C B (((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨X,Q,given⟩ := pencil_exists
  obtain ⟨⟨e,ee⟩,all⟩ := pencil_select given
  obtain ⟨sol,_,_,_,_,_,saved⟩ := all e ee
  exact ⟨X,Q,e,_,_,ee,sol,saved⟩



/-- These scalar laws use no selection or incidence decision, even
    the restricted one for a single unit. -/
theorem pencil_entry_laws (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e, Q e e) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) ∧
    (∀ R S, SameViews Q R → SameViews Q S → ∀ x y, R x y → S x y →
      ∀ a b, R a b ↔ S a b) ∧
    ∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (∀ x y, Q y x ↔ value x y e) ∧
    (∀ x y z w, value x y z → value x y w → Contact.Row Q z w) ∧
    (∀ a i, Contact.A Q e a → Q a i →
      (∀ x, ∃ y, mul a x y ∧ ∀ z, mul a x z → Contact.Row Q y z) ∧
      (∃ b, Contact.A Q e b ∧ (∃ i, Q b i) ∧ mul a b e ∧ mul b a e ∧
        ∀ x y, mul a x y ↔ mul b y x) ∧
      (∃ b, Contact.A Q e b ∧ (∃ i, Q b i) ∧ mul b b a)) ∧
    (∀ a b c i j, Contact.A Q e a → Q a i → Contact.A Q e b → Q b j → mul a b c →
      Contact.A Q e c ∧ (∃ t, Q c t) ∧ mul b a c ∧
      ∀ x y z, mul b x y → (mul a y z ↔ mul c x z)) := by
  obtain ⟨hit,base,ret⟩ := entries
  obtain ⟨e,_,ee,_⟩ := bare_unit base hit
  refine ⟨⟨e,ee⟩,pencil_family base ret hit,fun _ _ r s _ _ => pencil_cell_unique base ret r s,?_⟩
  intro k kk value mul
  refine ⟨pencil_level_one base ret kk,pencil_value_unique base ret kk,?_,
    fun _ _ _ _ _ a i b j => pencil_compose base ret kk a i b j _⟩
  intro a i ka ai
  obtain ⟨total,inv⟩ := pencil_inverse base ret kk ka ai
  exact ⟨total,inv,pencil_root base ret kk ka ai⟩

/-- One fixed unit, compared to all units, suffices. This is also
    necessary, and the quantified unit is internal to the statement. -/
theorem pencil_criterion (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    ∃ e, Q e e ∧ ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  have h := pencil_boundary entries.2.1 entries.2.2
  exact (entry_criterion entries).trans
    (Iff.trans ⟨fun d => ⟨entries.1,d⟩,fun p => p.2⟩ h)

/-- The same question in terms of the actual scalar graph.
    Each unit compared with one fixed reference has a value
    witnessed either as zero or as a scalar with a contact. -/
theorem pencil_measure (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    ∃ e, Q e e ∧
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ k, Q k k → ∃ z, value e k z ∧ (Origin Q z ∨ ∃ t, Q z t) := by
  apply (pencil_criterion entries).trans
  constructor
  · rintro ⟨e,ee,h⟩
    exact ⟨e,ee,fun k kk => (pencil_value_iff entries.2.1 entries.2.2 ee e k).mp (h k kk)⟩
  rintro ⟨e,ee,h⟩
  exact ⟨e,ee,fun k kk => (pencil_value_iff entries.2.1 entries.2.2 ee e k).mpr (h k kk)⟩

/-- Even the one-row condition can be proved and recorded
    unconditionally in an example. -/
theorem pencil_entry_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (C B : X → X → X → Prop),
    Q e e ∧ rax_solution Q e C B ∧
    hs_member C B ((((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∃ e, Q e e ∧ ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨X,Q,e,C,B,ee,sol,_⟩ := pencil_closed
  obtain ⟨hit,base,all⟩ := directional_recover sol ee
  obtain ⟨ret,_⟩ := (overlap_boundary base).mp all
  have entries := And.intro hit (And.intro base ret)
  exact ⟨X,Q,e,C,B,ee,sol,(hs_member_rule sol _).mp
    ⟨⟨entries,(pencil_criterion entries).mp ⟨e,C,B,ee,sol⟩⟩,hs_member_rule sol⟩⟩

#print axioms pencil_motion
#print axioms pencil_recover
#print axioms pencil_exists
#print axioms pencil_select
#print axioms pencil_closed
#print axioms pencil_entry_laws
#print axioms pencil_criterion
#print axioms pencil_measure
#print axioms pencil_entry_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
