import BranchPoolCount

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

/-- One diagonal cell detects exactly the nonempty
    sparse markings on the full domain. This applies even to
    unions with no live representation. -/
theorem branch_pool_signal (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧
        ∀ F, binary d R F → (diag (raw d R F) e j ↔ sparse d R F ∧ finds d R F) := by
  intro equal move stage level stable binary finds sparse raw flip
  intro diag
  let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
  let poolImage := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∃ lift, (∀ A, level d R A → SameViews Q (lift A)) ∧
        (∀ A B, level d R A → level d R B → equal (lift A) (lift B) → equal A B) ∧
        ∀ F, equal (W F) (stream d R lift F)) ∧
      ∀ i j, ∃ x y, ∀ F, W F i j ↔ raw d R F x y
  let rightRow := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∀ F i j, W F i j → ∃ k, Q i k
  let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
  let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
  let named := fun T => SameViews Q T ∨ blank T
  let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
  let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
  intro t n d two power R r
  obtain ⟨H,j,_,axis,hit,common,_⟩ := branch_trace_common w ee t n d two power R r
  have pool : poolImage d R (raw d R) :=
    ⟨⟨fun A => A,branch_last Q e o d R,fun _ _ _ _ h => h,fun _ _ _ => Iff.rfl⟩,
      fun i j => ⟨i,j,fun _ => Iff.rfl⟩⟩
  have row : rightRow (fun F => flip (raw d R F)) := by
    rintro F i k ⟨A,a,_,p⟩
    have v := (branch_transport w ee A (branch_last Q e o d R A a)).2.1
    exact branch_pool_row Q e o d R (fun _ => flip A)
      (.inl ⟨_,v,fun _ _ _ => Iff.rfl⟩) F i k p
  refine ⟨j,axis,?_⟩
  intro F f
  refine ⟨branch_pool_collision w ee d R _ _ pool row F e j,?_⟩
  rintro ⟨one,yes⟩
  have form : oneSource d R F :=
    ⟨f,(branch_sparse_native w ee back face sq miss turn t n d two power R r F f).1.mp one⟩
  exact (branch_trace_diagonal w ee back face sq miss turn t n d two power R r H common
    F form e j).1.mpr ⟨yes,hit⟩

#print axioms branch_pool_signal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
