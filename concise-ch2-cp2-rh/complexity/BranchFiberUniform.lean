import BranchFiberExact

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

/-- One signal sufficient for every later verification already admits
    one coherent witness decoder. Preserve all of its equalities without
    assuming that equality of arbitrary records can be decided. -/
theorem branch_fiber_uniform (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let verifies := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (Y F) T → binary m S (check T) ∧
          ∀ A B, level m S A → equal A B → (check T A ↔ V F B)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let recoversHit := fun d R m S V (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ get, coherent get ∧ serves d R m S V (fun F => get (Y F))
    ∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
      ∀ V Y, visible d R Y → verifies d R m S V Y →
        recoversHit d R m S V Y := by
  intro equal move stage level stable binary sameOn visible verifies finds rule serves coherent
  intro recoversHit
  intro d R m S s pick select V Y seen check
  obtain ⟨law,kept⟩ := (branch_fiber_verify Q e o d R m S V Y seen).mp check
  obtain ⟨reg,_,hold,_,_,back⟩ := branch_fiber_restrict Q e o d R m S V
  have ok := reg.mp law
  have read := (hold Y).mp kept
  let B := fun (F : (X → X → Prop) → Prop) A => level m S A ∧ V F A
  refine (back Y).mpr ((branch_fiber_criterion Q e o d R m S _ ok Y).1.mpr
    ⟨fun F => pick S (B F),?_,?_⟩)
  · intro F G f g eq
    exact (select S _ s (ok.1 F f)).2.2 S _ (fun _ _ => Iff.rfl) (ok.1 G g) (read F G f g eq)
  intro F f
  have out := select S _ s (ok.1 F f)
  exact ⟨out.1,out.2.1.mpr⟩

#print axioms branch_fiber_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
