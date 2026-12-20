import BranchInquiryControl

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

/-- A match at a proposed name is either impossible or
    exactly the mark at one parent. Testing that parent's singleton
    separates the two possibilities. -/
theorem branch_inquiry_literal (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
        ∀ x, ∃ A, level d R A ∧ ((∀ F, C F → ¬ matchAt W Y i j F x) ∨
          ∀ F, C F → (matchAt W Y i j F x ↔ F A)) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes productAt matchAt
  intro d R C W Y base inputs left right i j verdict x
  obtain ⟨A,a,need⟩ := branch_inquiry_control w ee d R C W Y base inputs left right i j verdict x
  have c := base.2 A a
  have tie := branch_trace_control w ee d R C W Y base inputs left right i j verdict
  have fixed (F : (X → X → Prop) → Prop) (f : C F) (p : F A) :
      matchAt W Y i j (point A) x ↔ matchAt W Y i j F x := by
    obtain ⟨l,r⟩ := tie F A f a p
    exact ⟨fun m => ⟨fun k => (l i k).symm.trans (m.1 k),(r x j).mp m.2⟩,
      fun m => ⟨fun k => (l i k).trans (m.1 k),(r x j).mpr m.2⟩⟩
  obtain ⟨z,m⟩ := (verdict _ c).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
  refine ⟨A,a,?_⟩
  rcases branch_row_cases w z x with eq|ne
  · have row := fun k => (m.1 k).trans (eq k)
    have v := (right.2 _ c).resolve_right (fun no => no z j m.2)
    have atPoint : matchAt W Y i j (point A) x := ⟨row,(views_through v row).mp ⟨z,m⟩⟩
    exact .inr (fun F f => ⟨need F f,fun p => (fixed F f p).mp atPoint⟩)
  refine .inl ?_
  intro F f hit
  have test := (fixed F f (need F f hit)).mpr hit
  exact ne (fun k => (m.1 k).symm.trans (test.1 k))

#print axioms branch_inquiry_literal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
