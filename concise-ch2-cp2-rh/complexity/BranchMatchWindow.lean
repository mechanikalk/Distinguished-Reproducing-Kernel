import BranchMatchProbe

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

/-- On a duplicated marking every right continuation
    sees the same obstruction at the unit. Its only possible
    positive answer comes from an origin on the empty marking. -/
theorem branch_match_window (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F, binary d R F →
      (∀ z, move (bothChildren m R F) e z ↔ ¬ finds d R F ∧ Origin Q z) ∧
      ∀ B j, ReadThrough Q (bothChildren m R F) B e j ↔
        ¬ finds d R F ∧ ∃ z, Origin Q z ∧ B z j := by
  intro equal move stage level stable binary finds raw siblings bothChildren
  intro d m hd twice R F f
  obtain ⟨_,any,thin⟩ := (branch_pool_children w ee face sq miss turn d m hd twice R).2 F f
  obtain ⟨empty,many⟩ := branch_match_signal w ee m R (siblings F)
  have row (z : X) : move (bothChildren m R F) e z ↔ ¬ finds d R F ∧ Origin Q z := by
    constructor
    · intro reading
      have no : ¬ finds d R F := by
        intro yes
        have hit := many.mpr (fun one => thin.mp one yes)
        exact (branch_match_graph w _ e).2.2.2.mp hit ⟨z,reading⟩
      have zero := (branch_match_graph w _ e).2.2.1.mp
        (empty.mpr (fun p => no (any.mp p)))
      exact ⟨no,fun k h => zero k ((reading k).mpr h)⟩
    rintro ⟨no,zero⟩ k
    refine ⟨?_,fun p => (zero k p).elim⟩
    rintro ⟨A,a,p,_⟩
    exact (no (any.mp ⟨A,a,p⟩)).elim
  refine ⟨row,?_⟩
  intro B j
  constructor
  · rintro ⟨z,middle,p⟩
    obtain ⟨no,zero⟩ := (row z).mp middle
    exact ⟨no,z,zero,p⟩
  rintro ⟨no,z,zero,p⟩
  exact ⟨z,(row z).mpr ⟨no,zero⟩,p⟩

#print axioms branch_match_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
