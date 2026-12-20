import BranchTraceJoin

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

/-- For every finite expression in products and transposes,
    liveness on the three positive corners forces the same comparison
    of the four corners. Blank intermediate tables are allowed. -/
theorem branch_trace_tree (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let flip := fun (A : X → X → Prop) i j => A j i
    let duo := fun A B U => point A U ∨ point B U
    let acrossPair := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      SameViews Q (W off) ∧
      equal (ReadThrough Q (W (point A)) (W (point B)))
        (ReadThrough Q (W off) (W (duo A B)))
    let threeLive := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      SameViews Q (W (point A)) ∧ SameViews Q (W (point B)) ∧ SameViews Q (W (duo A B))
    let products := fun d R C W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ Z, takes d R C Z → P Z) →
        (∀ Z, P Z → P (fun F => flip (Z F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    ∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
      ∀ A B, level d R A → level d R B → ¬ equal A B → C (duo A B) →
        ∀ Z, products d R C Z →
          (∀ F, C F → named (Z F)) ∧ (threeLive A B Z → acrossPair A B Z) := by
  intro equal move stage level stable binary blank named off point
  intro basic localCells takes flip duo acrossPair threeLive products
  intro d R C base inputs A B a b apart both Z path
  have ca := base.2 A a
  have cb := base.2 B b
  refine path (fun W => (∀ F, C F → named (W F)) ∧
    (threeLive A B W → acrossPair A B W)) ?_ ?_ ?_
  · intro W ok
    exact ⟨ok.2,fun h => branch_trace_pair w ee d R C W base inputs ok A B a b apart both
      h.1 h.2.1 h.2.2⟩
  · rintro W ⟨ok,law⟩
    have atF (F : (X → X → Prop) → Prop) (f : C F) :=
      (branch_trace_named w ee _ _ (ok F f) (ok F f)).2.2
    refine ⟨fun F f => (atF F f).1,?_⟩
    rintro ⟨l,r,t⟩
    have live : threeLive A B W :=
      ⟨(atF _ ca).2.mp l,(atF _ cb).2.mp r,(atF _ both).2.mp t⟩
    exact (branch_trace_join w ee A B W live (law live)).1
  rintro U V ⟨u,left⟩ ⟨v,right⟩
  have atF (F : (X → X → Prop) → Prop) (f : C F) :=
    branch_trace_named w ee _ _ (u F f) (v F f)
  refine ⟨fun F f => (atF F f).1,?_⟩
  rintro ⟨l,r,t⟩
  obtain ⟨la,ra⟩ := (atF _ ca).2.1.mp l
  obtain ⟨lb,rb⟩ := (atF _ cb).2.1.mp r
  obtain ⟨lc,rc⟩ := (atF _ both).2.1.mp t
  have x : threeLive A B U := ⟨la,lb,lc⟩
  have y : threeLive A B V := ⟨ra,rb,rc⟩
  exact (branch_trace_join w ee A B U x (left x)).2 V y (right y)

#print axioms branch_trace_tree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
