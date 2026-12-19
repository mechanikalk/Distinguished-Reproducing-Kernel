import BranchEarlierAnswers

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- A contact already distinguishes this table from every other
    one at the level, even when the tables have several names. -/
theorem branch_table_test (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    ∀ d R A, level d R A → binary d R (fun V => equal A V) := by
  intro equal move stage level stable binary d R A a
  obtain ⟨⟨j,hit⟩,only⟩ := branch_identify w ee (branch_last Q e o d R A a)
  constructor
  · intro U V uv
    exact ⟨fun h i j => (h i j).trans (uv i j),fun h i j => (h i j).trans (uv i j).symm⟩
  intro V v
  have eq := only e j hit V (branch_last Q e o d R V v)
  rcases (branch_binary_entry w ee d R e j).2 V v with p|no
  · exact .inl (eq.mp p)
  exact .inr (fun h => no (eq.mpr h))

/-- Start with every eligible target forbidden. Release a single
    parent and all its contact names at once. The two instances agree
    wherever that parent is absent from the retained support. -/
theorem branch_one_survivor (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let square := fun U => ReadThrough Q U U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
      ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∃ B : X → Prop,
        single m R B ∧ (∀ U, level m R U → ¬ avoids B U) ∧
        ∀ A, level d R A → ∃ C : X → Prop,
          single m R C ∧ finds m R (avoids C) ∧
          (∀ U, level m R U → (avoids C U ↔ equal A (square U))) ∧
          ∀ H, stable H → ¬ H A → seen d R H B C := by
  intro equal move stage level stable binary finds square query target avoids seen single d m hd dd R r
  let empty := fun _ : X → X → Prop => ¬ Q e e
  have none : binary d R empty := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have ban := branch_exclusions w ee back face sq miss turn d m hd dd R r
  have easy := branch_single_answer w ee back face sq miss turn d m hd dd R r
  obtain ⟨_,_,zero,_⟩ := ban empty none
  refine ⟨_,easy _ none,fun U u p => (zero U u).mp p ee,?_⟩
  intro A a
  have test := branch_table_test w ee d R A a
  obtain ⟨_,_,read,_,law⟩ := ban _ test
  refine ⟨_,easy _ test,law.mpr ⟨A,a,fun _ _ => Iff.rfl⟩,read,?_⟩
  intro H ok no j v p
  exact ⟨fun _ => ⟨v,fun eq => no ((ok _ _ eq).mpr p)⟩,fun _ => ⟨v,fun h => h ee⟩⟩

#print axioms branch_table_test
#print axioms branch_one_survivor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
