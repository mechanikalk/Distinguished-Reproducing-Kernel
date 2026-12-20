import BranchTraceDiagonal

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

/-- Two separately supplied factors work on exactly the same
    domains as a single table and its transpose. One positive
    column works for both orders and for all the domains. -/
theorem branch_trace_sharp (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let oneProduct := fun d R C =>
      ∃ W Y i j, takes d R C W ∧ takes d R C Y ∧ productAt d R C W Y i j
    let bothOrders := fun d R C j =>
      takes d R C (raw d R) ∧ takes d R C (fun F => flip (raw d R F)) ∧
      productAt d R C (raw d R) (fun F => flip (raw d R F)) e j ∧
      productAt d R C (fun F => flip (raw d R F)) (raw d R) e j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∃ H j, pos H ∧ Contact.A Q e j ∧ H e j ∧
        (equal H Q ↔ equal (diag R) Q) ∧
        (∀ F, oneSource d R F → ∀ i k,
          (diag (raw d R F) i k ↔ finds d R F ∧ H i k) ∧
          (diag (flip (raw d R F)) i k ↔ finds d R F ∧ H i k)) ∧
        ∀ C, basic d R C → (∀ F, C F → binary d R F) →
          (oneProduct d R C ↔ ∀ F, C F → oneSource d R F) ∧
          ((∀ F, C F → oneSource d R F) → bothOrders d R C j) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells contact appears takes oneSource raw flip diag
  intro pos productAt oneProduct bothOrders
  intro t n d two power R r
  obtain ⟨H,j,h,axis,hit,common,unit⟩ := branch_trace_common w ee t n d two power R r
  have law := branch_trace_diagonal w ee back face sq miss turn t n d two power R r H common
  refine ⟨H,j,h,axis,hit,unit,law,?_⟩
  intro C base inputs
  have native := branch_sparse_native w ee back face sq miss turn t n d two power R r
  have build (all : ∀ F, C F → oneSource d R F) : bothOrders d R C j := by
    have ok := (branch_repeat_raw w ee back face sq miss turn t n d two power R r C inputs
      (fun F f => (native F (inputs F f)).1.mpr (all F f).2)).1
    refine ⟨ok,branch_trace_flip w ee d R C _ ok,?_,?_⟩
    · exact fun F f => (law F (all F f) e j).1.trans ⟨fun p => p.1,fun p => ⟨p,hit⟩⟩
    exact fun F f => (law F (all F f) e j).2.trans ⟨fun p => p.1,fun p => ⟨p,hit⟩⟩
  refine ⟨⟨?_,?_⟩,build⟩
  · rintro ⟨W,Y,i,k,l,v,test⟩ F f
    have one := branch_trace_sparse w ee d R C W Y base inputs l v i k test F f
    exact ⟨inputs F f,(native F (inputs F f)).1.mp one⟩
  intro all
  obtain ⟨u,v,z,_⟩ := build all
  exact ⟨_,_,e,j,u,v,z⟩

#print axioms branch_trace_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
