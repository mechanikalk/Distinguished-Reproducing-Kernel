import BranchRunGate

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

/-- The same guiding answer works for the report. To transport the
    final answer use agreement of the chosen parents and stability
    of the predicate on that input. -/
theorem branch_report_fork (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let forkAt := fun d R (B : ((X → X → Prop) → Prop) → Prop)
        (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    ∀ name, tags name → ∀ d R B Y Z V, forkAt d R B Y Z V →
      (∀ F, binary d R F → level d R (Y F)) →
      (∀ F, binary d R F → level d R (Z F)) →
        forkAt d R B (report name Y) (report name Z) (report name V) := by
  intro equal move stage level stable binary forkAt root tags report
  intro name tag d R B Y Z V step left right F f
  have align (U : X → X → Prop) (u : level d R U) (eq : equal (V F) U) :
      equal (name (V F) (F (V F))) (name U (F U)) := by
    have v := branch_change Q e o d R _ _ u (fun x y => (eq x y).symm)
    exact (tag.2 _ _ (branch_last Q e o _ _ _ v) (branch_last Q e o _ _ _ u) _ _
      (f.2 _ v) (f.2 _ u)).mpr ⟨eq,f.1 _ _ eq⟩
  exact ⟨fun hit => align _ (left F f) ((step F f).1 hit),
    fun no => align _ (right F f) ((step F f).2 no)⟩

#print axioms branch_report_fork
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
