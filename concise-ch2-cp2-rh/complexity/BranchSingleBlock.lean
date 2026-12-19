import BranchChoicePin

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

/-- If the accepted outputs constitute one subtree, two contexts can
    use the same witness precisely when they project to the same earlier
    context. That is also the exact condition for preserving all checks. -/
theorem branch_single_block (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let serves := fun d h R (F : (X → X → Prop) → Prop) A U =>
      level d R U ∧ ∀ B, level h A B → F (ReadThrough Q B U)
    let picks := fun d q h R F (W : (X → X → Prop) → X → X → Prop) =>
      (∀ A, level q Q A → serves d h R F A (W A)) ∧
      ∀ A B, level q Q A → level q Q B → equal A B → equal (W A) (W B)
    let checks := fun d q h R (F : (X → X → Prop) → Prop) =>
      ∀ A, level q Q A → ∀ B C, level h A B → level h A C →
        ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
    let shared := fun d R (F : (X → X → Prop) → Prop) B C =>
      ∃ U, level d R U ∧ F (ReadThrough Q B U) ∧ F (ReadThrough Q C U)
    let agree := fun d R (F : (X → X → Prop) → Prop) B C =>
      ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
    ∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
      IntrinsicSum Q j k n → rpow_at Q e o t n d →
      ∀ R Z F, level q R Z → stable F → (∀ V, level d R V → (F V ↔ level h Z V)) →
        (∃ W, picks d q h R F W) ∧ checks d q h R F ∧
        ∀ A B, level q Q A → level q Q B → ∀ U V, level h A U → level h B V →
          (shared d R F U V ↔ equal A B) ∧ (agree d R F U V ↔ equal A B) := by
  intro equal move stage level stable serves picks checks shared agree
  intro t j k q h n d two jq kh jk nd R Z F z ok pin
  have nest := branch_nested w ee t j k q h n d two jq kh jk nd
  have parent := (branch_leaf w ee).2 h
  have rule := branch_common_witness w ee face turn t j k q h n d two jq kh jk nd R F ok
  have sel := rule.1.mpr ⟨Z,z,fun V v => (pin V ((nest R V).mpr ⟨Z,z,v⟩)).mpr v⟩
  have check := branch_check_support w ee face turn t j k q h n d two jq kh jk nd R F ok
  have all : checks d q h R F := by
    apply check.1.mpr
    intro A a U V u v
    have first := pin U ((nest R U).mpr ⟨A,a,u⟩)
    have last := pin V ((nest R V).mpr ⟨A,a,v⟩)
    refine first.trans (Iff.trans ?_ last.symm)
    exact ⟨fun p => (branch_reparent Q e o h A Z (parent A Z U U u p (fun _ _ => Iff.rfl)) V).mp v,
      fun p => (branch_reparent Q e o h A Z (parent A Z V V v p (fun _ _ => Iff.rfl)) U).mp u⟩
  refine ⟨sel,all,?_⟩
  intro A B a b U V u v
  obtain ⟨W,choice⟩ := sel
  have yes := choice.1 A a
  have same : equal A B → agree d R F U V := fun ab =>
    all A a U V u ((branch_reparent Q e o h A B ab V).mpr v)
  have only : shared d R F U V → equal A B := by
    rintro ⟨T',s,x,y⟩
    obtain ⟨Y,c,lift⟩ := (nest R T').mp s
    have prod (C D : X → X → Prop) (c' : level q Q C) (r : level h C D)
        (hit : F (ReadThrough Q D T')) : equal (ReadThrough Q C Y) Z := by
      have dd := (nest Q D).mpr ⟨_,c',r⟩
      have dt := (branch_terminal_product w ee d Q R D T' dd s R).mpr
        (fun _ _ => views_through s.1 (fun _ => Iff.rfl))
      exact (branch_terminal_product w ee h C Y D T' r lift Z).mp ((pin _ dt).mp hit)
    have hy := branch_last Q e o q R Y c
    have ha := branch_last Q e o q Q A a
    have hb := branch_last Q e o q Q B b
    exact branch_cancel_table w ee hy ha hb (fun i j => (branch_commute w ee hy ha i j).trans
      ((prod A U a u x i j).trans ((prod B V b v y i j).symm.trans (branch_commute w ee hb hy i j))))
  have both : agree d R F U V → shared d R F U V := fun cmp =>
    ⟨_,yes.1,yes.2 U u,(cmp _ yes.1).mp (yes.2 U u)⟩
  exact ⟨⟨only,fun eq => both (same eq)⟩,fun cmp => only (both cmp),same⟩

#print axioms branch_single_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
