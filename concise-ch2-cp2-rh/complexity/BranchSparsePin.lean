import BranchSparseLiteral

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

/-- At a specified unit entry the two-coordinate trip returns
    the target of that very pairing, or the empty table when it
    lies outside the level. This identity uses no input search. -/
theorem branch_sparse_pin (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    ∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ lift, orients lift →
      ∀ j F, (∀ A, level d R A → (F A ↔ A e j)) →
        (level d R (target Q e j) ∨ ¬ level d R (target Q e j)) ∧
        (finds d R F ↔ level d R (target Q e j)) ∧
        (level d R (target Q e j) →
          equal (stream d R lift F) (lift (target Q e j)) ∧
          equal (unpack (stream d R lift F)) (target Q e j)) ∧
        (¬ level d R (target Q e j) →
          blank (stream d R lift F) ∧ blank (unpack (stream d R lift F))) := by
  intro equal move stage level finds opposite cross paired target blank
  intro root orients stream unpack
  intro d hd R r lift up j F mark
  have test := branch_query_test w ee back face sq miss d hd R Q r (views_self Q) e j
  have atJ := (branch_query w ee back face sq miss Q (views_self Q) e j).2.1 e
    (fun _ => Iff.rfl)
  have answer : finds d R F ↔ level d R (target Q e j) := by
    refine Iff.trans ?_ (test.2 e (fun _ => Iff.rfl)).symm
    constructor
    · rintro ⟨A,a,x⟩
      exact ⟨A,a,(mark A a).mp x⟩
    rintro ⟨A,a,x⟩
    exact ⟨A,a,(mark A a).mpr x⟩
  have read := branch_sparse_read w ee back face sq miss d R lift up F
  refine ⟨test.1,answer,?_,?_⟩
  · intro a
    refine read.1 _ a ((mark _ a).mpr atJ.1) ?_
    intro A B x y u v
    exact ((branch_identify w ee (branch_last Q e o d R A x)).2 e j ((mark A x).mp u)
      B (branch_last Q e o d R B y)).mp ((mark B y).mp v)
  intro no
  constructor
  · rintro i k ⟨A,a,x,_⟩
    exact no (answer.mp ⟨A,a,x⟩)
  intro i k hit
  obtain ⟨_,A,a,x,_⟩ := (read.2 i k).mp hit
  exact no (answer.mp ⟨A,a,x⟩)

#print axioms branch_sparse_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
