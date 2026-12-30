import RHPolarDifference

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

/-- The only decision here is whether an individual row is inhabited.
    In particular no comparison between two units is an argument. -/
theorem polar_values (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    ∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y, ∃ z, value x y z ∧ ∀ w, value x y w → Contact.Row Q z w) ∧
    (∀ x, ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x)) ∧
    (∀ x, ∃ z, Contact.A Q e z ∧ Contact.Agree Q e x z) ∧
    (∀ x y, (∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x) := by
  obtain ⟨_,bare,ret⟩ := entries
  have total : ∀ x, Origin Q x ∨ ∃ t, Q x t := fun x =>
    (rows x).elim Or.inr (fun no => .inl (fun i h => no ⟨i,h⟩))
  intro e ee value
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  have get := polar_compute bare ret total zero ee
  refine ⟨?_,polar_norm bare ret total ee,?_,?_⟩
  · intro x y
    obtain ⟨z,v⟩ := get x y
    exact ⟨z,v,fun w => pencil_value_unique bare ret ee x y z w v⟩
  · intro x
    obtain ⟨z,v⟩ := get x e
    exact ⟨z,(affine_value bare ret ee x z).mp v⟩
  intro x y
  obtain ⟨z,v⟩ := get x y
  exact (pencil_value_iff bare ret ee x y).mpr ⟨z,v,total z⟩

/-- Entry return plus the arithmetic unit law supplies the entire
    projection requirement. The law is tested on every unit axis. -/
theorem polar_arithmetic (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ e, Q e e →
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ a, Contact.A Q e a → mul a e a) →
    ∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y, ∃ z, value x y z ∧ ∀ w, value x y w → Contact.Row Q z w) ∧
    (∀ x, ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x)) ∧
    (∀ x, ∃ z, Contact.A Q e z ∧ Contact.Agree Q e x z) ∧
    (∀ x y, (∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x) := by
  intro unit
  have total := (affine_all_units entries).mp unit
  exact polar_values entries (fun x => (total x).elim
    (fun h => .inr (fun ⟨i,xi⟩ => h i xi)) Or.inl)

/-- The forward implication uses polarization before invoking the
    previously established return criterion. -/
theorem polar_forward (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨e,_,ee,_⟩ := bare_unit entries.2.1 entries.1
  exact stable_full_iff.mpr ⟨entries,e,ee,fun k _ =>
    (polar_values entries rows e ee).2.2.2 e k⟩

theorem polar_reverse (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) := by
  obtain ⟨entries,all⟩ := stable_full_read given
  have total := (affine_all_units entries).mp (fun _ ee =>
    ((affine_axis entries.2.1 entries.2.2 ee).mpr (all _ ee)).1)
  exact ⟨entries,fun x => (total x).elim
    (fun h => .inr (fun ⟨i,xi⟩ => h i xi)) Or.inl⟩

/-- Exact comparison for every table, with the same entry equations
    and only the existence of a contact decided in each row. -/
theorem polar_return_iff :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ↔
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :=
  ⟨polar_reverse,fun h => polar_forward h.1 h.2⟩

/-- The same reduction expressed in the recovered multiplication. -/
theorem polar_unit_iff (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ↔
    (∀ e, Q e e →
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ a, Contact.A Q e a → mul a e a) := by
  constructor
  · intro given e ee
    exact ((affine_axis entries.2.1 entries.2.2 ee).mpr
      ((stable_full_read given).2 e ee)).1
  intro unit
  obtain ⟨e,_,ee,_⟩ := bare_unit entries.2.1 entries.1
  exact stable_full_iff.mpr ⟨entries,e,ee,fun k _ =>
    (polar_arithmetic entries unit e ee).2.2.2 e k⟩

#print axioms polar_values
#print axioms polar_arithmetic
#print axioms polar_forward
#print axioms polar_reverse
#print axioms polar_return_iff
#print axioms polar_unit_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
