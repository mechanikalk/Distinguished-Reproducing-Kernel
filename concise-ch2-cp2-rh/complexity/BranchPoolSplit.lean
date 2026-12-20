import BranchPoolTests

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

/-- On the empty route each test is controlled by
    a single parent or cannot distinguish any multiple marking
    from the empty input. -/
theorem branch_pool_split (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
    let splits := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (B off ∨ ¬ B off) ∧
      ((∃ A, level d R A ∧ ∀ F, binary d R F → ¬ F A → (B off ↔ B F)) ∨
        ∀ F, binary d R F → ¬ sparse d R F → (B off ↔ B F))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ B, poolTests d R B → splits d R B := by
  intro equal move stage level stable binary blank named off sparse
  intro raw flip poolTerm poolTests splits
  rintro t n d two power R r B ⟨W,i,j,tree,read⟩
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun no => no ee)⟩
  have seen := read off zero
  have silent (no : ¬ W off i j) (other : ∀ F, binary d R F → ¬ sparse d R F → ¬ W F i j) :
      splits d R B :=
    ⟨.inr (fun p => no (seen.mpr p)),.inr (fun F f many =>
      ⟨fun p => (no (seen.mpr p)).elim,fun p => (other F f many ((read F f).mpr p)).elim⟩)⟩
  rcases branch_pool_normal w ee d R W tree with ⟨S,s,eq⟩|⟨_,cells⟩|one
  · have link := seen.symm.trans (eq off i j)
    refine ⟨?_,.inr (fun F f _ => link.trans (((eq F i j).symm).trans (read F f)))⟩
    obtain ⟨x,row,_⟩ := branch_row s i
    rcases branch_cases w ee x j with yes|no
    · exact .inl (link.mpr ((row j).mpr yes))
    exact .inr (fun p => no ((row j).mp (link.mp p)))
  · obtain ⟨x,y,entry⟩ := cells i j
    rcases branch_pool_cell w ee d (branch_count w two power).1 R r x y with absent|⟨A,a,hit⟩
    · exact silent (fun p => absent off ((entry off).mp p))
        (fun F _ _ p => absent F ((entry F).mp p))
    have no : ¬ B off := fun p => (hit off zero.1).mp ((entry off).mp (seen.mpr p)) ee
    exact ⟨.inr no,.inl ⟨A,a,fun F f miss => ⟨fun p => (no p).elim,
      fun p => (miss ((hit F f.1).mp ((entry F).mp ((read F f).mpr p)))).elim⟩⟩⟩
  refine silent ?_ (fun F _ many p => many (one F i j p).1)
  intro p
  obtain ⟨_,_,h⟩ := (one off i j p).2
  exact h ee

#print axioms branch_pool_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
