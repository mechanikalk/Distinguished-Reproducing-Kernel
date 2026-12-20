import BranchSpanRecode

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

/-- A definite increasing condition on recovered counts has a
    least satisfying row whenever it holds at some count. Its
    threshold determines that row up to agreement. -/
theorem branch_span_least (w : rw_marked Q e o f M D P) :
    ∀ B : X → Prop, (∀ k, rc_count Q e o k → B k ∨ ¬ B k) →
      (∀ k h, rc_count Q e o k → rc_count Q e o h → ¬ ro_less Q e o h k → B k → B h) →
      ∀ m, rc_count Q e o m → B m →
        ∃ l, rc_count Q e o l ∧ ¬ ro_less Q e o m l ∧
          (∀ k, rc_count Q e o k → (B k ↔ ¬ ro_less Q e o k l)) ∧
          ∀ r, rc_count Q e o r → (∀ k, rc_count Q e o k → (B k ↔ ¬ ro_less Q e o k r)) →
            SameRow Q l r := by
  intro B test grow m hm bm
  let least := fun l => rc_count Q e o l ∧ B l ∧
    ∀ k, rc_count Q e o k → B k → ¬ ro_less Q e o k l
  have someRow : ∃ l, least l := by
    refine rc_induct hm (fun i => B i → ∃ l, least l) ?_ ?_ bm
    · intro i io bi
      refine ⟨i,rc_null io,bi,?_⟩
      exact fun k hk _ lt => (branch_bounds w k hk).1.2 (ro_lt_rows w lt am_refl io)
    intro i j hi ih step bj
    rcases test i hi with yes|no
    · exact ih yes
    refine ⟨j,rc_succ hi step,bj,?_⟩
    intro k hk bk lt
    refine no (grow k i hk hi ?_ bk)
    rcases branch_cut_successor w hi step hk lt with low|same
    · exact ro_reverse w low
    exact fun p => ro_strict w p (am_rev same)
  obtain ⟨l,hl,bl,lower⟩ := someRow
  refine ⟨l,hl,lower m hm bm,fun k hk => ⟨lower k hk,fun le => grow l k hl hk le bl⟩,?_⟩
  intro r hr cut
  rcases ro_total w (rc_self w hl) (rc_self w hr) with same|low|high
  · exact same
  · exact ((cut l hl).mp bl low).elim
  have br := (cut r hr).mpr (fun lt => ro_strict w lt am_refl)
  exact (lower r hr br high).elim

#print axioms branch_span_least
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
