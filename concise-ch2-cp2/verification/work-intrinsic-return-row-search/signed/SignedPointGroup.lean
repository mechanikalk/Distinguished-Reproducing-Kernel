import SignedSingleAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The two incidence relations differ. They give exactly the same
    test for when two names represent a point. -/
theorem hs_face_rows (sol : rax_solution Q e K L) (x y : X) :
    SameRow (KernelEdges K) x y ↔ SameRow (KernelEdges L) x y := by
  obtain ⟨a,b⟩ := hs_both_inputs sol
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp a)
  obtain ⟨_,_,_,_,_,g,m,n⟩ := au_criterion.mp (rax_solution_iff.mp b)
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := hs_comparison_unique w k l g m n
  obtain ⟨h,t⟩ := hs_face_of sol
  exact ((hs_face_edges h).row x y).trans ((rows x y).trans ((hs_face_edges t).row x y).symm)

theorem hs_same_group (sol : rax_solution Q e K L) (R : X → X → Prop) :
    (hs_isometry K R ↔ hs_isometry L R) ∧ (TableAction K R ↔ TableAction L R) := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨p,q⟩ := hs_face_of sol
  have forward (h : hs_isometry K R) : hs_isometry L R :=
    ⟨h.1,fun a b => (hs_both_from_one w k l h.1 (.inl h.2) a b).2⟩
  have back (h : hs_isometry L R) : hs_isometry K R :=
    ⟨h.1,fun a b => (hs_both_from_one w k l h.1 (.inr h.2) a b).1⟩
  refine ⟨⟨forward,back⟩,⟨?_,?_⟩⟩
  · intro h
    exact ⟨h.total,h.onto,fun a b =>
      h.respects ((hs_face_rows sol _ _).mpr a) ((hs_face_rows sol _ _).mpr b),
      (hs_single_data q (forward (hs_isometry_of p h))).2.2⟩
  intro h
  exact ⟨h.total,h.onto,fun a b =>
    h.respects ((hs_face_rows sol _ _).mp a) ((hs_face_rows sol _ _).mp b),
    (hs_single_data p (back (hs_isometry_of q h))).2.2⟩

theorem hs_action_reverse (a : TableAction K R) : TableAction K (Reverse R) :=
  ⟨a.onto,a.total,fun h g t => a.respects g h t,fun h g z => (a.compares h g z).symm⟩

theorem hs_action_chain (a : TableAction K R) (b : TableAction K S) :
    TableAction K (Chain R S) := by
  constructor
  · intro x
    obtain ⟨y,xy⟩ := a.total x
    obtain ⟨z,yz⟩ := b.total y
    exact ⟨z,y,xy,yz⟩
  · intro z
    obtain ⟨y,yz⟩ := b.onto z
    obtain ⟨x,xy⟩ := a.onto y
    exact ⟨x,y,xy,yz⟩
  · rintro x y u v xu yv ⟨z,xz,zy⟩
    exact ⟨z,a.respects xu am_refl xz,b.respects am_refl yv zy⟩
  rintro x y u v ⟨p,xp,pu⟩ ⟨q,yq,qv⟩ z
  exact (a.compares xp yq z).trans (b.compares pu qv z)

theorem hs_action_identity (face : hs_face K) : TableAction K (SameRow (Links K)) := by
  have d := hs_face_edges face
  refine ⟨fun x => ⟨x,am_refl⟩,fun y => ⟨y,am_refl⟩,?_,hs_face_cells face⟩
  intro x y u v xu yv xy
  exact am_trans (am_rev ((d.row x u).mp xu)) (am_trans xy ((d.row y v).mp yv))

theorem hs_action_cancel (face : hs_face K) (a : TableAction K R) (x y : X) :
    Chain R (Reverse R) x y ↔ SameRow (Links K) x y := by
  constructor
  · rintro ⟨u,xu,yu⟩
    have rows := (hs_single_data face (hs_isometry_of face a)).2.1
    exact (rows x y u u xu yu).mpr am_refl
  intro xy
  obtain ⟨u,xu⟩ := a.total x
  exact ⟨u,xu,a.respects (((hs_face_edges face).row x y).mpr xy) am_refl xu⟩

/-- All equalities of actions are pointwise equivalences. The identity
    relates all names of a point. No quotient or choice of names is used. -/
def hs_point_group (K : X → X → X → Prop) :=
  (∀ R, hs_isometry K R ↔ TableAction K (Chain R (SameRow (Links K)))) ∧
  (∀ R S : X → X → Prop, (∀ x, ∃ u, R x u) → TableAction K S →
    (∀ x u, R x u → S x u) → ∀ x y, S x y ↔ Chain R (SameRow (Links K)) x y) ∧
  TableAction K (SameRow (Links K)) ∧
  (∀ R S, TableAction K R → TableAction K S → TableAction K (Chain R S)) ∧
  (∀ R S T : X → X → Prop, ∀ x y, Chain (Chain R S) T x y ↔ Chain R (Chain S T) x y) ∧
  (∀ R, TableAction K R → TableAction K (Reverse R) ∧
    ∀ x y, (Chain (SameRow (Links K)) R x y ↔ R x y) ∧
      (Chain R (SameRow (Links K)) x y ↔ R x y) ∧
      (Chain R (Reverse R) x y ↔ SameRow (Links K) x y) ∧
      (Chain (Reverse R) R x y ↔ SameRow (Links K) x y))

theorem hs_face_group (face : hs_face K) : hs_point_group K := by
  refine ⟨hs_completion_iff face,fun _ _ => hs_completion_unique face,hs_action_identity face,
    fun _ _ => hs_action_chain,?_,?_⟩
  · intro R S T x y
    exact ⟨fun ⟨_,⟨_,a,b⟩,c⟩ => ⟨_,a,_,b,c⟩,fun ⟨_,a,_,b,c⟩ => ⟨_,⟨_,a,b⟩,c⟩⟩
  intro R h
  have g := hs_action_reverse h
  have d := hs_face_edges face
  refine ⟨g,?_⟩
  intro x y
  refine ⟨⟨?_,fun t => ⟨x,am_refl,t⟩⟩,⟨?_,fun t => ⟨y,t,am_refl⟩⟩,
    hs_action_cancel face h x y,hs_action_cancel face g x y⟩
  · rintro ⟨z,xz,zy⟩
    exact h.respects ((d.row z x).mpr (am_rev xz)) am_refl zy
  rintro ⟨z,xz,zy⟩
  exact h.respects am_refl ((d.row z y).mpr zy) xz

#print axioms hs_face_rows
#print axioms hs_same_group
#print axioms hs_action_reverse
#print axioms hs_action_chain
#print axioms hs_action_identity
#print axioms hs_action_cancel
#print axioms hs_point_group
#print axioms hs_face_group
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
