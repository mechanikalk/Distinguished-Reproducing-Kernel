import BranchMatchBase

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

/-- When a live factor transports a table with no matching
    rows or columns, neither kind of match can appear. -/
theorem branch_match_shift (w : rw_marked Q e o f M D P) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let flip := fun (A : X → X → Prop) i j => A j i
    let sameKind := fun i j => Origin Q i ↔ Origin Q j
    let fixedSide := fun B : X → X → Prop =>
      (∀ i j, SameRow Q i j → ∀ k, B i k ↔ B j k) ∧ (∀ i j, ¬ move B i j) ∧
      ∀ i j k, Origin Q i → sameKind j k → (B i j ↔ B i k)
    let blocked := fun B => fixedSide B ∧ fixedSide (flip B) ∧ ∀ i j, B i j ∨ ¬ B i j
    ∀ A B, SameViews Q A → blocked B → blocked (ReadThrough Q A B) := by
  intro move flip sameKind fixedSide blocked
  intro A B a b
  have cell (i z : X) (row : move A i z) (j : X) :
      ReadThrough Q A B i j ↔ B z j := by
    refine ⟨?_,fun p => ⟨z,row,p⟩⟩
    rintro ⟨x,r,p⟩
    exact (b.1.1 x z (fun k => (r k).symm.trans (row k)) j).mp p
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro i j same k
    obtain ⟨z,row⟩ := views_row (views_reverse a) i
    have other : move A j z := by
      intro x
      obtain ⟨y,col⟩ := views_row (views_reverse (views_transpose a)) x
      exact (col j).trans ((same y).symm.trans ((col i).symm.trans (row x)))
    exact (cell i z row k).trans (cell j z other k).symm
  · intro i j matchRow
    obtain ⟨z,row⟩ := views_row (views_reverse a) i
    exact b.1.2.1 z j (fun k => (cell i z row k).symm.trans (matchRow k))
  · intro i j k origin kind
    obtain ⟨z,row⟩ := views_row (views_reverse a) i
    have here := (branch_match_kind w A a i z row).mp origin
    exact (cell i z row j).trans ((b.1.2.2 z j k here kind).trans (cell i z row k).symm)
  · intro i j same k
    obtain ⟨z,row⟩ := views_row (views_reverse a) k
    exact (cell k z row i).trans ((b.2.1.1 i j same z).trans (cell k z row j).symm)
  · intro i j matchCol
    obtain ⟨z,col⟩ := views_row (views_transpose a) j
    have swap (x y : X) : Q x y ↔ Q y x := ⟨w.1 x y,w.1 y x⟩
    refine b.2.1.2.1 i z ?_
    intro k
    obtain ⟨x,row⟩ := views_row a k
    have back : move A x k := fun t => (row t).symm
    exact (cell x k back i).symm.trans ((matchCol x).trans
      ((swap j x).trans ((col x).trans ((back z).trans (swap k z)))))
  · intro i j k origin kind
    obtain ⟨x,r⟩ := views_row (views_reverse a) j
    obtain ⟨y,s⟩ := views_row (views_reverse a) k
    have both : sameKind x y := (branch_match_kind w A a j x r).symm.trans
      (kind.trans (branch_match_kind w A a k y s))
    exact (cell j x r i).trans ((b.2.1.2.2 i x y origin both).trans (cell k y s i).symm)
  intro i j
  obtain ⟨z,row⟩ := views_row (views_reverse a) i
  rcases b.2.2 z j with hit|miss
  · exact .inl ((cell i z row j).mpr hit)
  exact .inr (fun p => miss ((cell i z row j).mp p))

#print axioms branch_match_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
