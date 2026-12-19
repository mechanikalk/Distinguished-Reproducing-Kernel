import BranchCell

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

/-- A single proposed entry admits a test at every intrinsic depth.
    The candidate is recovered before any branch is explored. -/
theorem branch_occurs (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let occurs := fun d R i j => ∃ U, level d R U ∧ U i j
    ∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ i j,
      occurs d R i j ∨ ¬ occurs d R i j := by
  intro move stage level occurs d hd R r i j
  obtain ⟨p,_,test⟩ := branch_cell w ee i j
  rcases test with blank|⟨_,a,T,ap,_,_,_,_,check⟩
  · right
    rintro ⟨U,⟨_,_,_,u,_⟩,hit⟩
    exact blank.2 U u hit
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨y,_,ay,_⟩ := rpow_total w (ad_axis w ap) hd
  rcases branch_row_cases w y x with same|diff
  · exact .inl ((check d R r x ex).mpr (rpow_move w ay am_refl am_refl same))
  exact .inr (fun h => diff (rpow_unique w ay ((check d R r x ex).mp h)))

/-- The two answers are represented by precisely the two rows below
    the first split. Neither a branch ordering nor a choice is needed. -/
theorem branch_weight (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let occurs := fun d R i j => ∃ U, level d R U ∧ U i j
    let weight := fun d R i j b =>
      (occurs d R i j ∧ SameRow Q b e) ∨ (¬ occurs d R i j ∧ SameRow Q b o)
    ∀ t, IntrinsicSum Q e e t → ∀ d, rc_count Q e o d →
      ∀ R, SameViews Q R → ∀ i j,
        ∃ b, weight d R i j b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
          ∀ c, weight d R i j c ↔ SameRow Q b c := by
  intro move stage level occurs weight t two d hd R r i j
  have counts := (branch_binary w two).2
  rcases branch_occurs w ee d hd R r i j with yes|no
  · obtain ⟨he,lt⟩ := (counts e).mpr (.inr am_refl)
    refine ⟨e,.inl ⟨yes,am_refl⟩,he,lt,?_⟩
    intro c
    exact ⟨fun p => am_rev (p.resolve_right (fun no => no.1 yes)).2,
      fun ec => .inl ⟨yes,am_rev ec⟩⟩
  obtain ⟨ho,lt⟩ := (counts o).mpr (.inl am_refl)
  refine ⟨o,.inr ⟨no,am_refl⟩,ho,lt,?_⟩
  intro c
  exact ⟨fun p => am_rev (p.resolve_left (fun y => no y.1)).2,
    fun oc => .inr ⟨no,am_rev oc⟩⟩

/-- With no split left the test reads the given table directly. -/
theorem branch_bottom (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let occurs := fun d R i j => ∃ U, level d R U ∧ U i j
    ∀ d, SameRow Q d e → ∀ R, SameViews Q R → ∀ i j, occurs d R i j ↔ R i j := by
  intro move stage level occurs d de R r i j
  refine Iff.trans ?_ (branch_leaf_test w ee R r (fun U => U i j) (fun _ _ eq => eq i j))
  constructor
  · rintro ⟨U,⟨p,x,ex,s,a,ea,ax⟩,hit⟩
    exact ⟨U,⟨p,x,ex,s,a,ea,rpow_move w ax am_refl de am_refl⟩,hit⟩
  rintro ⟨U,⟨p,x,ex,s,a,ea,ax⟩,hit⟩
  exact ⟨U,⟨p,x,ex,s,a,ea,rpow_move w ax am_refl (am_rev de) am_refl⟩,hit⟩

#print axioms branch_occurs
#print axioms branch_weight
#print axioms branch_bottom
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
