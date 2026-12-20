import BranchTraceMatch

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

/-- The internal row matches used by a fixed positive entry
    number exactly as many as the eligible parents. Indices and
    row names are both compared by their original rows. -/
theorem branch_trace_count (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let matched := fun (C : ((X → X → Prop) → Prop) → Prop) W Y i j x =>
      ∃ F, C F ∧ matchAt W Y i j F x
    let indexedRows := fun d (H : X → Prop) =>
      ∃ I : X → X → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ x, I i x) ∧
        (∀ x, H x ↔ ∃ i, I i x) ∧
        ∀ i x, I i x → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j y, I j y → (SameRow Q i j ↔ SameRow Q x y)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
        takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
          indexedRows d (matched C W Y i j) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes productAt matchAt matched indexedRows
  intro t n d two power R r C W Y base inputs left right i j verdict
  obtain ⟨I,full,onto,faith⟩ := branch_index_level w ee t n d two power R r
  let via := fun k x => ∃ A F, I k A ∧ C F ∧ F A ∧ matchAt W Y i j F x
  refine ⟨via,?_,?_,?_⟩
  · intro k hk low
    obtain ⟨A,a⟩ := full k hk low
    have z := (onto A).mpr ⟨k,a⟩
    have c := base.2 A z
    have yes : point A A := fun _ _ => Iff.rfl
    obtain ⟨x,hit⟩ := (verdict _ c).mpr ⟨A,z,yes⟩
    exact ⟨x,A,point A,a,c,yes,hit⟩
  · intro x
    constructor
    · rintro ⟨F,f,m⟩
      obtain ⟨A,a,p⟩ := (verdict F f).mp ⟨x,m⟩
      obtain ⟨k,h⟩ := (onto A).mp a
      exact ⟨k,A,F,h,f,p,m⟩
    rintro ⟨_,_,F,_,f,_,m⟩
    exact ⟨F,f,m⟩
  rintro k x ⟨A,F,a,f,p,m⟩
  obtain ⟨hk,low,rel⟩ := faith k A a
  refine ⟨hk,low,?_⟩
  rintro l y ⟨B,G,b,g,q,v⟩
  have cmp := branch_trace_match w ee d R C W Y base inputs left right i j verdict F G A B x y f g
    ((onto A).mpr ⟨k,a⟩) ((onto B).mpr ⟨l,b⟩) p q m v
  exact (rel l B b).trans cmp.symm

#print axioms branch_trace_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
