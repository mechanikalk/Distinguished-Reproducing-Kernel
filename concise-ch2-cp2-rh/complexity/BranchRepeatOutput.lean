import BranchRepeatRow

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

/-- For the unit probes, the whole final table is the original
    base on positive inputs and blank on the empty marking. -/
theorem branch_repeat_output (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ J, normalized d Q J → ∀ R, SameViews Q R → ∀ F, oneSource d R F →
        ∀ i j, J (raw d R F) i j ↔ finds d R F ∧ R i j := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw normalized
  intro t n d two power J norm R r F input
  have law := branch_sparse_native w ee back face sq miss turn t n d two power R r F input.1
  have one := law.1.mpr input.2
  have read := branch_repeat_read w ee d Q J norm
  have pos (hit : finds d R F) : equal (J (raw d R F)) R := by
    obtain ⟨A,a,x⟩ := hit
    have same := law.2.2.2 A a x one
    have lev := branch_change Q e o d R A _ a (fun i j => (same i j).symm)
    exact fun i j => (read.2.2.2 R _ lev i j).trans (views_through r (fun _ => Iff.rfl))
  intro i j
  refine ⟨?_,fun h => (pos h.1 i j).mpr h.2⟩
  intro hit
  have live := (read.2.1 _ (law.2.1.mp one).1 i j hit).1
  obtain ⟨_,_,A,a,x,_⟩ := branch_repeat_axis w ee _ live
  exact ⟨⟨A,a,x⟩,(pos ⟨A,a,x⟩ i j).mp hit⟩

#print axioms branch_repeat_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
