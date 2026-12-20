import BranchInquiryParents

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

/-- Testing individual middle names gives exactly the
    parent splits. An impossible name always gives a negative
    reading. -/
theorem branch_inquiry_rows (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
      (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
        ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
      ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
    let rowTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ x, ∀ F, B F ↔ matchAt W Y i j F x
    ∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
      takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
        readsParents d R C (rowTests W Y i j) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes productAt matchAt readsParents rowTests
  intro d R C W Y base inputs left right i j verdict
  have law := branch_inquiry_literal w ee d R C W Y base inputs left right i j verdict
  constructor
  · rintro B ⟨x,test⟩
    obtain ⟨A,a,absent|present⟩ := law x
    · have no (F : (X → X → Prop) → Prop) (f : C F) : ¬ B F :=
        fun p => absent F f ((test F).mp p)
      exact ⟨fun F f => .inr (no F f),A,a,fun F G f g _ =>
        ⟨fun p => (no F f p).elim,fun p => (no G g p).elim⟩⟩
    have hit (F : (X → X → Prop) → Prop) (f : C F) : B F ↔ F A :=
      (test F).trans (present F f)
    refine ⟨?_,A,a,?_⟩
    · intro F f
      rcases (inputs F f).2 A a with p|n
      · exact .inl ((hit F f).mpr p)
      exact .inr (fun h => n ((hit F f).mp h))
    intro F G f g same
    exact (hit F f).trans (same.trans (hit G g).symm)
  intro A a
  have c := base.2 A a
  obtain ⟨x,m⟩ := (verdict _ c).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
  obtain ⟨B,_,rule⟩ := law x
  have literal := rule.resolve_left (fun no => no _ c m)
  have eq : equal A B := (literal _ c).mp m
  exact ⟨fun F => matchAt W Y i j F x,⟨x,fun _ => Iff.rfl⟩,
    fun F f => (literal F f).trans ((inputs F f).1 A B eq).symm⟩

#print axioms branch_inquiry_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
