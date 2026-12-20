import BranchPoolPreserve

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

/-- After copying a mark to both children, a cell of
    any expression is uniformly present, uniformly absent or
    exactly one specified parent test. There is no depth bound
    on the products inside the observation. -/
theorem branch_pool_literal (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let childTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m W i j, IntrinsicSum Q d d m ∧ poolTerm m R W ∧
        ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
    ∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ B, childTests d R B →
      (∀ F, binary d R F → B F) ∨ (∀ F, binary d R F → ¬ B F) ∨
      ∃ A, level d R A ∧ ∀ F, binary d R F → (B F ↔ F A) := by
  intro equal move stage level stable binary blank named raw flip
  intro poolTerm siblings childTests
  rintro d hd R r B ⟨m,W,i,j,step,tree,read⟩
  have lifted := (branch_pool_children w ee face sq miss turn d m hd step R).2
  rcases branch_pool_normal w ee m R W tree with ⟨S,s,eq⟩|⟨_,cells⟩|one
  · obtain ⟨x,row,_⟩ := branch_row s i
    rcases branch_cases w ee x j with hit|no
    · exact .inl (fun F f => (read F f).mp ((eq _ i j).mpr ((row j).mpr hit)))
    exact .inr (.inl (fun F f p => no ((row j).mp ((eq _ i j).mp ((read F f).mpr p)))))
  · obtain ⟨x,y,entry⟩ := cells i j
    rcases branch_pool_cell w ee m (branch_add w hd hd step) R r x y with no|⟨U,u,hit⟩
    · exact .inr (.inl (fun F f p => no _ ((entry _).mp ((read F f).mpr p))))
    have a := ((branch_project w d m hd step R U).mp u).2
    exact .inr (.inr ⟨_,a,fun F f => (read F f).symm.trans
      ((entry _).trans (hit _ (lifted F f).1.1))⟩)
  refine .inr (.inl ?_)
  intro F f p
  obtain ⟨thin,yes⟩ := one _ i j ((read F f).mpr p)
  exact (lifted F f).2.2.mp thin ((lifted F f).2.1.mp yes)

#print axioms branch_pool_literal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
