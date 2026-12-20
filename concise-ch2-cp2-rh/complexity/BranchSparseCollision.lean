import BranchSparseOmit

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

/-- A single contact after pairing forces every marked parent in
    the pool to agree. It also exhibits a marked parent. -/
theorem branch_sparse_collision (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    ∀ d R lift, orients lift → ∀ F i j, paired (stream d R lift F) i j →
      sparse d R F ∧ finds d R F := by
  intro equal move stage level root orients stream opposite cross paired sparse finds
  intro d R lift up F i j
  rintro ⟨z,row,x,opp,A,a,mark,hit⟩
  have live := branch_last Q e o d R
  have child (B : X → X → Prop) (b : level d R B) : SameViews Q (lift B) :=
    (up.1 B (live B b)).1
  have second := (branch_crossing w ee back face sq miss (lift A) (child A a)).1
  have contact : cross (lift A) z j := ⟨x,opp,hit⟩
  obtain ⟨k,col⟩ := views_row (views_reverse (views_transpose second)) j
  obtain ⟨U,u,p,t⟩ := (row k).mpr ((col z).mp contact)
  have pin (B : X → X → Prop) (b : level d R B) (q : F B) : equal U B := by
    refine (up.2 U B (live U u) (live B b)).mp ?_
    exact branch_included_rows w ee (lift U) (lift B) (child U u) (child B b) i k t z
      (fun l h => (row l).mp ⟨U,u,p,h⟩) (fun l h => (row l).mp ⟨B,b,q,h⟩)
  refine ⟨?_,A,a,mark⟩
  intro B C b c q r v y
  exact (pin B b q v y).symm.trans (pin C c r v y)

#print axioms branch_sparse_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
