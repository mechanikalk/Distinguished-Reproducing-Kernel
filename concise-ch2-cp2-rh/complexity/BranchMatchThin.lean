import BranchMatchKind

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

/-- A table constant on the origin and nonorigin
    classes cannot match any inhabited row. Two representatives
    suffice to test each of its rows for emptiness. -/
theorem branch_match_thin (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let sameKind := fun i j => Origin Q i ↔ Origin Q j
    let flat := fun S : X → X → Prop =>
      (∀ i j k l, sameKind i k → sameKind j l → (S i j ↔ S k l)) ∧ ∀ i j, S i j ∨ ¬ S i j
    ∀ S, flat S → (∀ i j, move S i j → Origin Q j) ∧
      ∀ i, (∀ j, ¬ S i j) ∨ (∃ j, S i j) := by
  intro move sameKind flat
  intro S s
  have active (x a y b : X) (p : Q x a) (q : Q y b) : sameKind x y :=
    ⟨fun no => (no a p).elim,fun no => (no b q).elim⟩
  constructor
  · intro i j row k p
    have touch (x a : X) (q : Q x a) : Q x j := by
      have same := active k j x a (w.1 _ _ p) q
      exact w.1 _ _ ((row x).mp ((s.1 i k i x Iff.rfl same).mp ((row k).mpr p)))
    obtain ⟨n,_,⟨a,q⟩,apart⟩ := (branch_examples w ee).1
    exact apart ⟨j,touch e e ee,touch n a q⟩
  intro i
  rcases s.2 i o with hit|zero
  · exact .inr ⟨o,hit⟩
  rcases s.2 i e with hit|unit
  · exact .inr ⟨e,hit⟩
  refine .inl ?_
  intro j p
  rcases ag_classify w j with blank|⟨a,q⟩
  · exact zero ((s.1 i j i o Iff.rfl ⟨fun _ => ra_origin w,fun _ => blank⟩).mp p)
  exact unit ((s.1 i j i e Iff.rfl (active j a e e q ee)).mp p)

#print axioms branch_match_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
