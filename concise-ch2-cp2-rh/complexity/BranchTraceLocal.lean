import BranchTraceCommon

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

/-- A positive entry on a singleton identifies the entire output.
    Its controlling parent either agrees with the singleton, forcing
    the same output on every input marking it, or gives the empty
    input the same output. -/
theorem branch_trace_local (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
      ∀ A, level d R A → SameViews Q (W (point A)) →
        equal (W (point A)) (W off) ∨
        ∀ F, C F → F A → equal (W (point A)) (W F) := by
  intro equal move stage level stable binary blank named off point basic localCells takes
  intro d R C W base inputs allowed A a live
  have c := base.2 A a
  obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee live
  obtain ⟨U,u,read⟩ := allowed.1 _ c e j
  have force (F : (X → X → Prop) → Prop) (f : C F) (same : point A U ↔ F U) :
      equal (W (point A)) (W F) := by
    have entry := (read F f same).mp hit
    rcases allowed.2 F f with v|empty
    · exact (pin e j hit _ v).mp entry
    exact (empty e j entry).elim
  rcases (inputs _ c).2 U u with eq|no
  · refine .inr ?_
    intro F f mark
    exact force F f ⟨fun _ => ((inputs F f).1 A U eq).mp mark,fun _ => eq⟩
  exact .inl (force off base.1 ⟨fun p => (no p).elim,fun p => (p ee).elim⟩)

#print axioms branch_trace_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
