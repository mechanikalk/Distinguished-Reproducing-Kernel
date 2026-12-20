import BranchTraceSparse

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

/-- Keeping just a representative of the matched row identifies
    the marked parent up to agreement. This uses only the two
    supplied factors and the defining equations of the product. -/
theorem branch_trace_match (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
        ∀ F G A B x y, C F → C G → level d R A → level d R B → F A → G B →
          matchAt W Y i j F x → matchAt W Y i j G y → (SameRow Q x y ↔ equal A B) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes productAt matchAt
  intro d R C W Y base inputs left right i j verdict F G A B x y f g a b p q m n
  have step := branch_trace_control w ee d R C W Y base inputs left right i j verdict
  have first := (step F A f a p).1
  have last := (step G B g b q).1
  constructor
  · intro xy
    obtain ⟨u,_,_,_⟩ := branch_trace_factors w ee d R C W Y left right i j verdict F G f g
      ⟨A,a,p⟩ ⟨B,b,q⟩
    obtain ⟨k,_,hit,_,_⟩ := branch_product_contact w ee _ _ (left.2 F f) (right.2 F f)
      i j ⟨x,m⟩
    have other := (n.1 k).mpr ((xy k).mp ((m.1 k).mp hit))
    have same := ((branch_identify w ee u).2 i k hit _ ((left.2 G g).resolve_right
      (fun no => no i k other))).mp other
    have sep := (branch_trace_points w ee d R C W Y base inputs left right i j verdict).1
    exact sep A B a b (fun s t => (first s t).trans ((same s t).trans (last s t).symm))
  intro eq
  have both := (step G A g a (((inputs G g).1 A B eq).mpr q)).1
  exact fun k => (m.1 k).symm.trans ((first i k).symm.trans ((both i k).trans (n.1 k)))

#print axioms branch_trace_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
