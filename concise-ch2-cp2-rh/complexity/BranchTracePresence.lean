import BranchTraceSign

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

/-- If every singleton is live then either the empty input is
    live too, or every marking in the domain has at most one
    parent. The alternative propagates through the entire expression. -/
theorem branch_trace_presence (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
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
    ∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
      ∀ W, products d R C W → (∀ A, level d R A → SameViews Q (W (point A))) →
        SameViews Q (W off) ∨ ∀ F, C F → sparse d R F := by
  intro equal move stage level stable binary blank named off point
  intro sparse basic localCells takes flip products
  intro d R C base inputs W tree
  let good := fun (Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
    (∀ F, C F → named (Z F)) ∧
    ((∀ A, level d R A → SameViews Q (Z (point A))) →
      SameViews Q (Z off) ∨ ∀ F, C F → sparse d R F)
  suffices out : good W from out.2
  refine tree good ?_ ?_ ?_
  · intro Z ok
    refine ⟨ok.2,?_⟩
    intro live
    rcases ok.2 off base.1 with v|no
    · exact .inl v
    refine .inr (branch_sparse_block w ee d R C Z base inputs ok.2 ok.1 ?_)
    intro A a eq
    obtain ⟨j,hit⟩ := (branch_identify w ee (live A a)).1
    exact no e j ((eq e j).mpr hit)
  · rintro Z ⟨form,ih⟩
    have rev (F : (X → X → Prop) → Prop) (f : C F) :=
      (branch_trace_named w ee _ _ (form F f) (form F f)).2.2
    refine ⟨fun F f => (rev F f).1,?_⟩
    intro live
    rcases ih (fun A a => (rev _ (base.2 A a)).2.mp (live A a)) with v|one
    · exact .inl ((rev _ base.1).2.mpr v)
    exact .inr one
  rintro U V ⟨u,left⟩ ⟨v,right⟩
  have both (F : (X → X → Prop) → Prop) (f : C F) :=
    branch_trace_named w ee _ _ (u F f) (v F f)
  refine ⟨fun F f => (both F f).1,?_⟩
  intro live
  have split (A : X → X → Prop) (a : level d R A) := (both _ (base.2 A a)).2.1.mp (live A a)
  rcases left (fun A a => (split A a).1) with first|one
  · rcases right (fun A a => (split A a).2) with second|one
    · exact .inl (views_product w.1 first second)
    exact .inr one
  exact .inr one

#print axioms branch_trace_presence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
