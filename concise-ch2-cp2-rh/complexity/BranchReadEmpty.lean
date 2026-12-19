import BranchReportSize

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

/-- The literal two-sided unit query on the product decides
    emptiness in both directions. Its answer is definite. -/
theorem branch_read_empty (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F →
        (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
      ∀ A, level d R A → marks t e (W (equal A))
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
        (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
    ∀ t, IntrinsicSum Q e e t → ∀ d R M, codes t d R M →
      emptyOn d R (fun F => query Q e e (M F)) := by
  intro equal move stage level stable binary finds marks within codes query emptyOn
  intro t two d R M tag F ok
  obtain ⟨⟨i,_,value⟩,yes⟩ := tag.1 F ok
  have u := value.1
  have pin := (branch_target_cover w ee back face sq miss _ (views_product w.1 u u)).2 e
  have cell := ((branch_query w ee back face sq miss Q (views_self Q) e e).2.2 _ u).trans pin.symm
  have mark := ((branch_marks w ee t two).2.2.1 i _ value).2.2
  have hit := cell.trans mark.2.1
  have test := hit.trans mark.1
  have definite : query Q e e (M F) ∨ ¬ query Q e e (M F) := by
    rcases branch_row_cases w i o with io|ne
    · exact .inl (test.mpr io)
    exact .inr (fun q => ne (test.mp q))
  have neg : ¬ query Q e e (M F) ↔ finds d R F :=
    ⟨fun no => yes.mpr (fun p => no (hit.mpr p)),fun h q => yes.mp h (hit.mp q)⟩
  exact ⟨definite,⟨fun q h => neg.mpr h q,fun no => definite.resolve_right (fun h => no (neg.mp h))⟩,neg⟩

#print axioms branch_read_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
