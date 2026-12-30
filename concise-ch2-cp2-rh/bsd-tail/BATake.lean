import BEReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- CountRead already stores the sum of the indices. Removing one
    actual cell subtracts one from the count and its index from the sum. -/
theorem ba_take (w : rw_marked Q e o f M D P)
    (read : CountRead Q e o C m a s)
    (move : ∀ i j, C i → SameRow Q i j → C j) (hit : BQSeen Q e o C m x) :
    ∃ b v, CountRead Q e o (fun i => C i ∧ ¬ SameRow Q i x) m b v ∧
      IntrinsicSum Q b e a ∧ IntrinsicSum Q v x s := by
  let keep := fun i => C i ∧ ¬ SameRow Q i x
  have plus := (an_group w).reversible.toProbeSum.total
  refine (read (fun p i u =>
    ((¬ Within Q e o x p) → CountRead Q e o keep p i u) ∧
    (Within Q e o x p → ∃ b v, CountRead Q e o keep p b v ∧
      IntrinsicSum Q b e i ∧ IntrinsicSum Q v x u)) ?_ ?_).2 hit.2.2.1
  · intro p i u po io uo
    refine ⟨fun _ => count_read_start po io uo,?_⟩
    rintro ⟨d,hd,xd⟩
    exact (hit.2.1 (ro_proper w (roc_nonnegative w hit.1) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl po).mp xd)).1).elim
  intro p t i u j v hp prev pt step
  have le : Within Q e o p t := ⟨e,count_one w,pt⟩
  constructor
  · intro no
    have before := prev.1 (fun xp => no (within_trans w xp le))
    rcases step with ⟨yes,ij,ut⟩|⟨miss,ij,uv⟩
    · have ne : ¬ SameRow Q t x := fun tx =>
        no ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev tx)⟩
      exact count_read_next hp before pt (.inl ⟨⟨yes,ne⟩,ij,ut⟩)
    exact count_read_next hp before pt (.inr ⟨fun h => miss h.1,ij,uv⟩)
  intro xt
  rcases hs_row_cases w x t with eq|ne
  · have before := prev.1 (fun xp => read_no_back w
      (show Smaller Q e o p t from ⟨e,count_one w,am_one_live w,pt⟩)
      (by obtain ⟨d,hd,xd⟩ := xp; exact ⟨d,hd,(ag_rows w eq am_refl am_refl).mp xd⟩))
    obtain ⟨_,ij,ut⟩ := step.resolve_right (fun no => no.1 (move x t hit.2.2.2 eq))
    exact ⟨i,u,count_read_next hp before pt (.inr ⟨fun h => h.2 (am_rev eq),am_refl,am_refl⟩),
      ij,(ag_rows w am_refl eq am_refl).mpr ut⟩
  obtain ⟨b,r,old,bi,rx⟩ := prev.2 (bqh_back w pt xt ne)
  rcases step with ⟨yes,ij,ut⟩|⟨miss,ij,uv⟩
  · obtain ⟨c,rt⟩ := plus r t
    exact ⟨i,c,count_read_next hp old pt (.inl ⟨⟨yes,fun tx => ne (am_rev tx)⟩,bi,rt⟩),
      ij,bp_swap w rx ut rt⟩
  exact ⟨b,r,count_read_next hp old pt (.inr ⟨fun h => miss h.1,am_refl,am_refl⟩),
    (ag_rows w am_refl am_refl ij).mp bi,(ag_rows w am_refl am_refl uv).mp rx⟩

#print axioms ba_take
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
