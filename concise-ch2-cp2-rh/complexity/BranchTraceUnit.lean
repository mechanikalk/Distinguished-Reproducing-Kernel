import BranchTraceFull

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

/-- The same unit cell works at every level above the original
    relation. For any base it works precisely when the base's
    transport fixes the unit table. -/
theorem branch_trace_unit (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let bothOrders := fun d R C j =>
      takes d R C (raw d R) ∧ takes d R C (fun F => flip (raw d R F)) ∧
      productAt d R C (raw d R) (fun F => flip (raw d R F)) e j ∧
      productAt d R C (fun F => flip (raw d R F)) (raw d R) e j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        (productAt d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e e ↔
          equal (diag R) Q) ∧
        (equal (diag R) Q → bothOrders d R (oneSource d R) e) := by
  intro equal move stage level stable binary finds blank named localCells
  intro contact appears takes oneSource raw flip diag productAt bothOrders
  intro t n d two power R r
  obtain ⟨H,_,h,_,_,unit,law,build⟩ :=
    branch_trace_sharp w ee back face sq miss turn t n d two power R r
  obtain ⟨_,base,_,_,A,a⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  have works (q : equal (diag R) Q) : bothOrders d R (oneSource d R) e := by
    have fixed := (unit.mpr q e e).mpr ee
    obtain ⟨u,v,_⟩ := (build _ base (fun _ f => f.1)).2 (fun _ f => f)
    exact ⟨u,v,fun F f => (law F f e e).1.trans ⟨fun p => p.1,fun p => ⟨p,fixed⟩⟩,
      fun F f => (law F f e e).2.trans ⟨fun p => p.1,fun p => ⟨p,fixed⟩⟩⟩
  refine ⟨⟨?_,fun q => (works q).2.2.1⟩,works⟩
  intro report
  have yes := base.2 A a
  have hit := (report _ yes).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
  have entry := ((law _ yes e e).1.mp hit).2
  exact unit.mp (((branch_identify w ee h.1).2 e e entry Q (views_self Q)).mp ee)

#print axioms branch_trace_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
