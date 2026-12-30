import RHStableRead
import RHMotionComparison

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


/-- The weaker entry equations determine the row from two directions,
    and give a cancellation and comparison law for the addition graph
    wherever it has outputs. -/
theorem stable_entry_laws (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ f, Q f f ∧ (∀ a, Contact.A Q e a → ¬ Q f a) ∧
      ∀ x y, Contact.Row Q x y ↔
        (∀ t, Contact.A Q e t → (¬ Q x t ↔ ¬ Q y t)) ∧
        (∀ t, Contact.A Q f t → (¬ Q x t ↔ ¬ Q y t))) ∧
    (∀ k x y d o, Origin Q o → ActiveLink Q x y d o →
      ((∀ t, Contact.A Q k t → (¬ Q x t ↔ ¬ Q y t)) ↔ ∀ t, Contact.A Q k t → ¬ Q d t)) ∧
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a x y u v, add a x y → add a u v →
      (Contact.Row Q x u ↔ Contact.Row Q y v) ∧
      ∀ k, (∀ t, Contact.A Q k t → (¬ Q x t ↔ ¬ Q u t)) ↔
        (∀ t, Contact.A Q k t → (¬ Q y t ↔ ¬ Q v t)) := by
  obtain ⟨hit,bare,ret⟩ := entries
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  obtain ⟨i,_,ii,_⟩ := bare_unit bare hit
  refine ⟨⟨i,ii⟩,?_,?_,stable_add bare live hit⟩
  · intro e ee
    obtain ⟨f,ff,off,_⟩ := overlap_perpendicular bare live ee
    refine ⟨f,ff,off,?_⟩
    intro x y
    have sep := stable_separation (x:=x) (y:=y) bare live ee ff off ee
      (fun h => h e (.inl am_refl) ee)
    have left := stable_direction (x:=x) (y:=y) bare live e hit
    have right := stable_direction (x:=x) (y:=y) bare live f hit
    exact sep.trans ⟨fun h => ⟨left.mp h.2,right.mp h.1⟩,fun h => ⟨right.mpr h.2,left.mpr h.1⟩⟩
  intro k x y d o zero link
  exact (stable_direction bare live k hit).symm.trans (stable_difference bare live k zero link)

/-- Extract the entry equations and settle the comparison at EVERY
    unit. The decision is a conclusion of the full test. -/
theorem stable_full_read (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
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
    ∀ e, Q e e → ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  obtain ⟨hit,bare,all⟩ := overlap_forward (pencil_forward given)
  obtain ⟨ret,dec⟩ := (overlap_boundary bare).mp all
  refine ⟨⟨hit,bare,ret⟩,?_⟩
  intro e ee k kk
  have same := pencil_visible bare ret kk e
  exact (dec k e kk (.inr ee)).imp same.mp (fun no h => no (same.mpr h))

/-- Precisely what is set aside in the weaker question. Neither
    implication needs the existence of a solution or any motion. -/
theorem stable_full_iff :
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
    ∃ e, Q e e ∧ ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  constructor
  · intro h
    obtain ⟨entries,all⟩ := stable_full_read h
    obtain ⟨e,_,ee,_⟩ := bare_unit entries.2.1 entries.1
    exact ⟨entries,e,ee,all e ee⟩
  rintro ⟨⟨hit,bare,ret⟩,test⟩
  have dec := ((pencil_boundary bare ret).mpr test).2
  exact pencil_reverse ⟨hit,bare,overlap_upgrade bare ret dec⟩

/-- The full test recovers the December 17 comparisons and the
    motion laws at one and the same pair of marks before selection. -/
theorem stable_before_selection (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  obtain ⟨hit,bare,all⟩ := overlap_forward (pencil_forward given)
  have ret := directional_forward ⟨bare,all⟩
  exact ⟨(before_selection_point ret).1.mp hit,fun _ ee => before_selection_at ret ee⟩

/-- Historical equivalence. Only this comparison uses the converse
    of the earlier characterization. -/
theorem stable_december_iff :
    (∃ e,
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :=
  december_same_tables.trans (overlap_same_tables.symm.trans pencil_same_tables.symm)

#print axioms stable_entry_laws
#print axioms stable_full_read
#print axioms stable_full_iff
#print axioms stable_before_selection
#print axioms stable_december_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
