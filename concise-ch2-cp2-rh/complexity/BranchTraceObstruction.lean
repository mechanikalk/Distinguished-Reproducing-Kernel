import BranchTraceTree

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

/-- A common positive cell on the three nonempty markings
    would also be positive at the empty marking. This argument
    permits arbitrary depth, repeated factors and transposes. -/
theorem branch_trace_obstruction (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let flip := fun (A : X → X → Prop) i j => A j i
    let duo := fun A B U => point A U ∨ point B U
    let products := fun d R C W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ Z, takes d R C Z → P Z) →
        (∀ Z, P Z → P (fun F => flip (Z F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let reportsAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (Z F i j ↔ finds d R F)
    let throughTree := fun d R C => ∃ Z i j, products d R C Z ∧ reportsAt d R C Z i j
    ∀ d R C, basic d R C → (∀ F, C F → binary d R F) → throughTree d R C →
      ∀ A B, level d R A → level d R B → C (duo A B) → equal A B := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes flip duo products reportsAt throughTree
  intro d R C base inputs test A B a b both
  obtain ⟨Z,i,j,path,read⟩ := test
  have ca := base.2 A a
  have cb := base.2 B b
  refine ((inputs _ ca).2 B b).resolve_right ?_
  intro apart
  obtain ⟨ok,law⟩ := branch_trace_tree w ee d R C base inputs A B a b apart both Z path
  have x := (read _ ca).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
  have y := (read _ cb).mpr ⟨B,b,fun _ _ => Iff.rfl⟩
  have z := (read _ both).mpr ⟨A,a,.inl (fun _ _ => Iff.rfl)⟩
  have u := (ok _ ca).resolve_right (fun no => no i j x)
  have v := (ok _ cb).resolve_right (fun no => no i j y)
  have t := (ok _ both).resolve_right (fun no => no i j z)
  obtain ⟨s,eq⟩ := law ⟨u,v,t⟩
  have pin := (branch_identify w ee u).2 i j x
  have merge := branch_product_congr (Q:=Q) ((pin _ t).mp z)
    (show equal (Z (point B)) (Z (point B)) from fun _ _ => Iff.rfl)
  have common := branch_cancel_table w ee t v s (fun l k =>
    (merge l k).symm.trans ((eq l k).trans (branch_commute w ee s t l k)))
  obtain ⟨_,_,bad⟩ := (read _ base.1).mp ((common i j).mp y)
  exact bad ee

#print axioms branch_trace_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
