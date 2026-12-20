import BranchRepeatCross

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

/-- The size of the group sharing one live output comes from
    the varying input alone. Its indexing uses the recovered power. -/
theorem branch_repeat_index (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let merged := fun (J : (X → X → Prop) → X → X → Prop) U V =>
      named V ∧ equal (J U) (J V)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ J, cycles n J → ∀ U, SameViews Q U → indexed d (merged J U) := by
  intro equal indexed blank named tie cycles merged
  intro t n d two power J path U u
  obtain ⟨K,norm⟩ := (branch_repeat_normal w ee t two n J path).2 d power
  obtain ⟨A,a,eq⟩ := norm.2.2 U u
  have out := views_congr (views_product w.1 norm.1 a.1) (fun i j => (eq i j).symm)
  obtain ⟨j,hit⟩ := (branch_identify w ee out).1
  obtain ⟨S,s,law⟩ := branch_repeat_fiber w ee d K J norm U (.inl u) e j hit
  obtain ⟨I,full,onto,faith⟩ := branch_index_level w ee t n d two power S s.1
  refine ⟨I,full,?_,faith⟩
  intro V
  refine Iff.trans ?_ (onto V)
  constructor
  · rintro ⟨v,same⟩
    exact (law V v).1.mp ((law V v).2.mpr same)
  intro b
  have v : named V := .inl (branch_last Q e o d S V b)
  exact ⟨v,(law V v).2.mp ((law V v).1.mpr b)⟩

#print axioms branch_repeat_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
