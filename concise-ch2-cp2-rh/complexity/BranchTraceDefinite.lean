import BranchTraceDual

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

/-- Every cell of a product expression has a definite
    reading. The original pairing and row comparison decide it. -/
theorem branch_trace_definite (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let flip := fun (A : X → X → Prop) i j => A j i
    let products := fun d R C W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ Z, takes d R C Z → P Z) →
        (∀ Z, P Z → P (fun F => flip (Z F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    ∀ d R C Z, products d R C Z → ∀ F, C F →
      named (Z F) ∧ ∀ i j, Z F i j ∨ ¬ Z F i j := by
  intro move stage level blank named localCells takes flip products
  intro d R C Z tree F f
  have ok : named (Z F) := by
    refine tree (fun W => named (W F)) (fun _ h => h.2 F f) ?_ ?_
    · exact fun _ h => (branch_trace_named w ee _ _ h h).2.2.1
    exact fun _ _ u v => (branch_trace_named w ee _ _ u v).1
  refine ⟨ok,?_⟩
  intro i j
  rcases ok with live|no
  · obtain ⟨x,row⟩ := views_row (views_reverse live) i
    obtain ⟨a,p,_⟩ := ap_total w x j
    have hit := (row j).trans (branch_entry w ee x j)
    rcases branch_row_cases w a e with same|ne
    · exact .inl (hit.mpr (ap_compat w p am_refl am_refl same))
    exact .inr (fun h => ne (ap_unique w p (hit.mp h)))
  exact .inr (no i j)

#print axioms branch_trace_definite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
