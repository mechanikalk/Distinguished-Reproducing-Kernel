import BranchRepeatNecessary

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

/-- A unit-row contact already detects the presence of a mark.
    Every repeated return preserves this question, including the
    identity with no returns at all. -/
theorem branch_repeat_row (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let rowHit := fun (U : X → X → Prop) => ∃ j, Contact.A Q e j ∧ U e j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ F, oneSource d R F →
        (rowHit (raw d R F) ↔ finds d R F) ∧
        ∀ h J, cycles h J → (rowHit (J (raw d R F)) ↔ finds d R F) := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw tie cycles rowHit
  intro t n d two power R r F input
  have law := branch_sparse_native w ee back face sq miss turn t n d two power R r F input.1
  have one := law.1.mpr input.2
  have rawHit : rowHit (raw d R F) ↔ finds d R F := by
    constructor
    · rintro ⟨_,_,A,a,x,_⟩
      exact ⟨A,a,x⟩
    rintro ⟨A,a,x⟩
    obtain ⟨j,axis,hit⟩ := branch_repeat_axis w ee A (branch_last Q e o d R A a)
    exact ⟨j,axis,A,a,x,hit⟩
  refine ⟨rawHit,?_⟩
  intro h J path
  obtain ⟨hh,reduce⟩ := branch_repeat_normal w ee t two h J path
  obtain ⟨m,_,size,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hh
  obtain ⟨K,norm⟩ := reduce m size
  constructor
  · rintro ⟨j,_,hit⟩
    have live := ((branch_repeat_read w ee m K J norm).2.1 _
      (law.2.1.mp one).1 e j hit).1
    exact rawHit.mp (branch_repeat_axis w ee _ live)
  rintro ⟨A,a,x⟩
  have eq := law.2.2.2 A a x one
  have v := views_congr (branch_last Q e o d R A a) (fun i j => (eq i j).symm)
  obtain ⟨B,b,same⟩ := norm.2.2 _ v
  exact branch_repeat_axis w ee _ (views_congr (views_product w.1 norm.1 b.1)
    (fun i j => (same i j).symm))

#print axioms branch_repeat_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
