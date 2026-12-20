import BranchTraceReturn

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

/-- A match requires a positive entry of one factor that
    is absent on the empty marking. Its controlling parent can
    be fixed before learning any marks. -/
theorem branch_inquiry_control (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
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
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
      move (W F) i x ∧ Y F x j
    ∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
      takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
        ∀ x, ∃ A, level d R A ∧ ∀ F, C F → matchAt W Y i j F x → F A := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes productAt matchAt
  intro d R C W Y base inputs left right i j verdict x
  have atCell (Z : ((X → X → Prop) → Prop) → X → X → Prop) (ok : takes d R C Z)
      (u v : X) (no : ¬ Z off u v) (need : ∀ F, C F → matchAt W Y i j F x → Z F u v) :
      ∃ A, level d R A ∧ ∀ F, C F → matchAt W Y i j F x → F A := by
    obtain ⟨A,a,read⟩ := ok.1 off base.1 u v
    refine ⟨A,a,?_⟩
    intro F f h
    exact ((inputs F f).2 A a).resolve_right (fun miss =>
      no ((read _ f ⟨fun p => (p ee).elim,fun p => (miss p).elim⟩).mpr (need F f h)))
  have fixed := (branch_trace_definite w ee d R C Y
    (fun _ start _ _ => start _ right) off base.1).2 x j
  rcases fixed with hit|no
  · have v := (right.2 off base.1).resolve_right (fun no => no x j hit)
    obtain ⟨k,col⟩ := views_row (views_reverse (views_transpose v)) j
    have q : Q x k := (col x).mp hit
    refine atCell W left i k ?_ (fun _ _ m => (m.1 k).mpr q)
    intro p
    have live := (left.2 off base.1).resolve_right (fun no => no i k p)
    obtain ⟨_,_,bad⟩ := (verdict off base.1).mp
      ((views_through_column live (fun z => (col z).symm)).mpr p)
    exact bad ee
  exact atCell Y right x j no (fun _ _ m => m.2)

#print axioms branch_inquiry_control
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
