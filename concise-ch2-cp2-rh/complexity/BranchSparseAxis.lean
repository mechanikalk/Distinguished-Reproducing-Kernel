import BranchSparseProbe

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

/-- All the contacts of a supplied table mark the same parents
    as one column of the unit row on the original axis. For a
    blank table the origin is a column that always rejects. -/
theorem branch_sparse_axis (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let columnInput := fun d R (F : (X → X → Prop) → Prop) =>
      ∃ j, Contact.A Q e j ∧ ∀ A, level d R A → (F A ↔ A e j)
    ∀ d R F, oneSource d R F → columnInput d R F := by
  intro equal move stage level stable binary blank named contact appears
  intro oneSource columnInput
  rintro d R F ⟨_,T,form,hit⟩
  rcases form with v|blank
  · obtain ⟨i,h⟩ := (branch_identify w ee v).1
    obtain ⟨_,b,value,_,_,law,_⟩ := branch_level w ee v h
    obtain ⟨j,axis,star,_⟩ := am_star_total w value.1
    have z := (law e j).mpr (ap_swap w (ap_scalar w axis) (am_star_rev w star))
    refine ⟨j,frame_direction.mpr axis,?_⟩
    intro A a
    refine (hit A a).trans ⟨?_,fun p => ⟨e,j,p,z⟩⟩
    rintro ⟨u,k,y,x⟩
    have eq := ((branch_identify w ee v).2 u k x A (branch_last Q e o d R _ a)).mp y
    exact (eq e j).mp z
  refine ⟨o,frame_direction.mpr (am_star_axis w am_star_zero),?_⟩
  intro A a
  obtain ⟨i,h⟩ := views_row (views_reverse (branch_last Q e o d R A a)) e
  refine (hit A a).trans ⟨?_,?_⟩
  · rintro ⟨u,k,_,x⟩
    exact (blank u k x).elim
  intro x
  exact (ra_origin w i (w.1 _ _ ((h o).mp x))).elim

#print axioms branch_sparse_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
