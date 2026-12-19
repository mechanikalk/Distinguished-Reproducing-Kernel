import BranchWalkProduct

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

/-- A singleton outside the retained parents leaves the empty
    response unchanged. It must therefore agree with the fallback,
    and even that exception disappears if emptiness is distinguished. -/
theorem branch_required_reads (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    ∀ d R W, selects d R W → ∀ H, binary d R H →
      (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) →
      (∃ A, level d R A ∧ ∀ U, level d R U → ¬ equal A U → H U) ∧
      (separates d R W → ∀ U, level d R U → H U) := by
  intro equal move stage level stable binary finds off selects separates
  intro d R W pick H h keep
  obtain ⟨get,rule⟩ := pick
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun p => p ee)⟩
  have fallback := (rule off zero (W off) (fun _ _ => Iff.rfl)).1
  have hidden (U : X → X → Prop) (u : level d R U) (no : ¬ H U) :
      equal (W off) (W (equal U)) :=
    keep (equal U) (branch_table_test w ee d R U u)
      (fun V _ v uv => no ((h.1 U V uv).mpr v))
  have hit (U : X → X → Prop) (u : level d R U) : finds d R (equal U) :=
    ⟨U,u,fun _ _ => Iff.rfl⟩
  refine ⟨⟨get (W off),fallback,?_⟩,?_⟩
  · intro U u apart
    refine (h.2 U u).resolve_right ?_
    intro no
    have eq := hidden U u no
    have same := (rule (equal U) (branch_table_test w ee d R U u) (W off)
      (fun i j => (eq i j).symm)).2 (hit U u)
    exact apart (fun i j => (same i j).symm)
  intro sep U u
  exact (h.2 U u).resolve_right (fun no =>
    sep (equal U) (branch_table_test w ee d R U u) (hidden U u no) (hit U u))

#print axioms branch_required_reads
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
