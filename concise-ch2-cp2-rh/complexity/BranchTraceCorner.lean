import BranchTraceZero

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

/-- If two distinct singleton inputs give one common live
    table, that table is also supplied on the empty input. -/
theorem branch_trace_corner (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    ∀ d R C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
      ∀ A B, level d R A → level d R B → ¬ equal A B →
        SameViews Q (W (point A)) → equal (W (point A)) (W (point B)) →
          equal (W (point A)) (W off) := by
  intro equal move stage level stable binary blank named off point
  intro basic localCells takes
  intro d R C W base inputs ok A B a b apart v eq
  obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee v
  obtain ⟨U,u,read⟩ := ok.1 off base.1 e j
  have h : W off e j := by
    rcases (inputs _ (base.2 A a)).2 U u with au|no
    · refine (read _ (base.2 B b) ⟨fun p => (p ee).elim,?_⟩).mpr ((eq e j).mp hit)
      intro bu
      exact (apart (fun x y => (au x y).trans (bu x y).symm)).elim
    exact (read _ (base.2 A a) ⟨fun p => (p ee).elim,fun p => (no p).elim⟩).mpr hit
  exact (pin e j hit _ ((ok.2 off base.1).resolve_right (fun no => no e j h))).mp h

#print axioms branch_trace_corner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
