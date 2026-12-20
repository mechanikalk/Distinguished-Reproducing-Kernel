import BranchMatchSignal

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

/-- For nonempty inputs copied to both roots, allowing
    the row and direction relations adds no nonconstant observation
    beyond reading one fixed parent, even with arbitrary nesting. -/
theorem branch_match_literal (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let matchTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        P (fun _ => SameRow Q) → P (fun _ => Contact.A Q) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let matchTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m W i j, IntrinsicSum Q d d m ∧ matchTerm m R W ∧
        ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
    let splitTests := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
      ∀ B, J B → (∀ F, C F → finds d R F → B F) ∨
        (∀ F, C F → finds d R F → ¬ B F) ∨
        ∃ A, level d R A ∧ ∀ F, C F → finds d R F → (B F ↔ F A)
    ∀ d, rc_count Q e o d → ∀ R, SameViews Q R →
      ∀ C, (∀ F, C F → binary d R F) → splitTests d R C (matchTests d R) := by
  intro equal move stage level stable binary finds blank named raw
  intro flip siblings matchTerm matchTests splitTests
  let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
  rintro d hd R r C inputs B ⟨m,W,i,j,step,term,read⟩
  have pushed := (branch_pool_children w ee face sq miss turn d m hd step R).2
  rcases branch_match_form w ee m R W term with ⟨S,s,eq⟩|⟨_,cells⟩|other
  · obtain ⟨x,row,_⟩ := branch_row s i
    rcases branch_cases w ee x j with hit|no
    · exact .inl (fun F f _ => (read F (inputs F f)).mp ((eq _ i j).mpr ((row j).mpr hit)))
    exact .inr (.inl (fun F f _ p => no ((row j).mp ((eq _ i j).mp ((read F (inputs F f)).mpr p)))))
  · obtain ⟨x,y,entry⟩ := cells i j
    rcases branch_pool_cell w ee m (branch_add w hd hd step) R r x y with no|⟨U,u,hit⟩
    · exact .inr (.inl (fun F f _ p => no _ ((entry _).mp ((read F (inputs F f)).mpr p))))
    have a := ((branch_project w d m hd step R U).mp u).2
    exact .inr (.inr ⟨_,a,fun F f _ => (read F (inputs F f)).symm.trans
      ((entry _).trans (hit _ (pushed F (inputs F f)).1.1))⟩)
  let many := fun G => finds m R G ∧ ¬ sparse m R G
  obtain ⟨S,s,eq⟩ := other many (.inr (fun _ h => h))
  have common (F : (X → X → Prop) → Prop) (f : C F) (yes : finds d R F) : B F ↔ S i j := by
    obtain ⟨_,live,one⟩ := pushed F (inputs F f)
    exact (read F (inputs F f)).symm.trans
      (eq _ ⟨live.mpr yes,fun single => one.mp single yes⟩ i j)
  have test : S i j ∨ ¬ S i j := by
    rcases s with x|x
    · exact x.2.2 i j
    exact x.2 i j
  rcases test with hit|no
  · exact .inl (fun F f yes => (common F f yes).mpr hit)
  exact .inr (.inl (fun F f yes p => no ((common F f yes).mp p)))

#print axioms branch_match_literal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
