import BranchMatchThin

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

/-- Neither row agreement nor direction has any row or column
    matching an entire row of the original relation. -/
theorem branch_match_base (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let flip := fun (A : X → X → Prop) i j => A j i
    let sameKind := fun i j => Origin Q i ↔ Origin Q j
    let fixedSide := fun B : X → X → Prop =>
      (∀ i j, SameRow Q i j → ∀ k, B i k ↔ B j k) ∧ (∀ i j, ¬ move B i j) ∧
      ∀ i j k, Origin Q i → sameKind j k → (B i j ↔ B i k)
    let blocked := fun B => fixedSide B ∧ fixedSide (flip B) ∧ ∀ i j, B i j ∨ ¬ B i j
    (blocked (SameRow Q) ∧ blocked (Contact.A Q)) := by
  intro move flip sameKind fixedSide blocked
  have both (B : X → X → Prop) (sym : ∀ i j, B i j ↔ B j i)
      (side : fixedSide B) (test : ∀ i j, B i j ∨ ¬ B i j) : blocked B := by
    refine ⟨side,⟨?_,?_,?_⟩,test⟩
    · intro i j ij k
      exact (sym k i).trans ((side.1 i j ij k).trans (sym j k))
    · intro i j row
      exact side.2.1 i j (fun k => (sym i k).trans (row k))
    intro i j k zero kind
    exact (sym j i).trans ((side.2.2 i j k zero kind).trans (sym i k))
  have atZero (i : X) (zero : Origin Q i) (j : X) : SameRow Q i j ↔ Origin Q j :=
    ⟨fun eq k h => zero k ((eq k).mpr h),
      fun z k => ⟨fun h => (zero k h).elim,fun h => (z k h).elim⟩⟩
  have axis (i j : X) (zero : Origin Q i) : Contact.A Q i j := by
    refine .inr ?_
    rintro ⟨k,h,_⟩
    exact zero k h
  have swap (i j : X) : Contact.A Q i j → Contact.A Q j i := by
    rintro (same|no)
    · exact .inl (fun k => (same k).symm)
    refine .inr ?_
    rintro ⟨k,jk,ik⟩
    exact no ⟨k,ik,jk⟩
  have change (i j : X) (ij : SameRow Q i j) (k : X) : Contact.A Q i k → Contact.A Q j k := by
    rintro (same|no)
    · exact .inl (fun t => (same t).trans (ij t))
    refine .inr ?_
    rintro ⟨t,jt,kt⟩
    exact no ⟨t,(ij t).mpr jt,kt⟩
  constructor
  · refine both (SameRow Q) (fun _ _ => ⟨fun h => am_rev h,fun h => am_rev h⟩)
      ⟨?_,?_,?_⟩ (branch_row_cases w)
    · intro i j ij k
      exact ⟨fun ik => am_trans (am_rev ij) ik,fun jk => am_trans ij jk⟩
    · intro i j row
      obtain ⟨u,ju,apart⟩ := branch_second w ee ((row i).mp am_refl)
      exact apart ((row u).mpr ju)
    intro i j k zero kind
    exact (atZero i zero j).trans (Iff.trans kind (atZero i zero k).symm)
  refine both (Contact.A Q) (fun i j => ⟨swap i j,swap j i⟩) ⟨?_,?_,?_⟩ ?_
  · intro i j ij k
    exact ⟨change i j ij k,change j i (am_rev ij) k⟩
  · intro i j row
    exact ra_origin w j (w.1 _ _ ((row o).mp (swap o i (axis o i (ra_origin w)))))
  · intro i j k zero _
    exact ⟨fun _ => axis i k zero,fun _ => axis i j zero⟩
  intro i j
  rcases self_dichotomy w i j with yes|hit
  · exact .inl yes
  rcases branch_row_cases w j i with same|apart
  · exact .inl (.inl same)
  refine .inr ?_
  rintro (same|no)
  · exact apart same
  exact no hit

#print axioms branch_match_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
