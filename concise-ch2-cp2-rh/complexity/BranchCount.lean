import BranchJoin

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

variable {m : X}

/-- Starting with the two opposite solutions at one step, identify
    exactly which powers lie over each. A row over the first solution
    cannot coincide with a row over the second. -/
theorem branch_partition (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (dd : IntrinsicSum Q d d m)
    (ax : Aligned Q e x) (live : ¬ SameRow Q x o) :
    let over := fun k y a => Aligned Q e a ∧ rpow_at Q e o a k y
    ∃ p q, Aligned Q e p ∧ ¬ SameRow Q p o ∧ Aligned Q e q ∧ ¬ SameRow Q q o ∧
      (∀ a, over m x a ↔ over d p a ∨ over d q a) ∧
      ∀ a b, over d p a → over d q b → ¬ SameRow Q a b := by
  intro over
  obtain ⟨p,pa,pp⟩ := rr_root w ax
  obtain ⟨q,_,pq,diff,qq,_⟩ := branch_other w pp live
  refine ⟨p,q,pa,fun z => live ((am_zero w pp).mpr (.inl z)),
    ad_axis w qq,fun z => live ((am_zero w qq).mpr (.inl z)),?_,?_⟩
  · intro a
    constructor
    · rintro ⟨aa,h⟩
      obtain ⟨u,_,power,_⟩ := rpow_total w aa hd
      have uu := (rpow_add_iff w power power dd).mp h
      rcases rr_square_split w pp uu with same|neg
      · exact .inl ⟨aa,rpow_move w power am_refl am_refl (am_rev same)⟩
      exact .inr ⟨aa,rpow_move w power am_refl am_refl (an_unique w neg pq)⟩
    rintro (⟨aa,h⟩|⟨aa,h⟩)
    · exact ⟨aa,rpow_add w h h dd pp⟩
    exact ⟨aa,rpow_add w h h dd qq⟩
  exact fun _ _ h k ab => diff (rpow_congr w h.2 k.2 ab am_refl)

/-- The recovered count of distinct rows is exactly the power of the
    double unit. Construct the full indexing relation at the same time.
    No ambient notion of a finite set or of cardinality enters. -/
theorem branch_count (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d) :
    let indexed := fun d (A : X → Prop) =>
      ∃ R : X → X → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ a, R i a) ∧
        (∀ a, A a ↔ ∃ i, R i a) ∧
        ∀ i a, R i a → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j b, R j b → (SameRow Q i j ↔ SameRow Q a b)
    rc_count Q e o d ∧ ¬ SameRow Q d o ∧ ∀ x, Aligned Q e x → ¬ SameRow Q x o →
      indexed d (fun a => Aligned Q e a ∧ rpow_at Q e o a d x) := by
  intro indexed
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have pos := ro_rise w (ro_unit w).1 (ro_unit w) two
  refine rpow_induct power (fun _ m => rc_count Q e o m ∧ ¬ SameRow Q m o ∧
    ∀ x, Aligned Q e x → ¬ SameRow Q x o →
      indexed m (fun a => Aligned Q e a ∧ rpow_at Q e o a m x)) ?_ ?_
  · intro _ m _ me
    refine ⟨branch_count_row w he (am_rev me),fun h => am_one_live w (am_trans (am_rev me) h),?_⟩
    intro x ax _
    refine ⟨fun i a => rc_count Q e o i ∧ ro_less Q e o i m ∧ SameRow Q a x,?_,?_,?_⟩
    · exact fun i hi lt => ⟨x,hi,lt,am_refl⟩
    · intro a
      constructor
      · rintro ⟨aa,h⟩
        exact ⟨o,rc_null am_refl,ro_lt_rows w ((ro_pos_iff w).mp (ro_unit w)) am_refl
          (am_rev me),rpow_congr w (rpow_one w aa) h am_refl (am_rev me)⟩
      rintro ⟨_,_,_,same⟩
      exact ⟨am_along ax (am_rev same),
        rpow_move w (rpow_one w ax) (am_rev same) (am_rev me) am_refl⟩
    rintro i a ⟨hi,lt,h⟩
    refine ⟨hi,lt,?_⟩
    rintro j b ⟨hj,lt',h'⟩
    exact ⟨fun _ => am_trans h (am_rev h'),fun _ =>
      am_trans (branch_first w hi (ro_lt_rows w lt am_refl me))
        (am_rev (branch_first w hj (ro_lt_rows w lt' am_refl me)))⟩
  intro i j k m prev ih step product
  have kk := ad_right w (an_group w) two am_one_left am_one_left product
  refine ⟨branch_add w ih.1 ih.1 kk,(rpow_positive w pos (rpow_succ prev step product)).2,?_⟩
  intro x ax live
  obtain ⟨p,q,pa,hp,qa,hq,cover,apart⟩ := branch_partition w ih.1 kk ax live
  exact branch_join w ih.1 ih.2.1 kk cover apart (ih.2.2 p pa hp) (ih.2.2 q qa hq)

#print axioms branch_partition
#print axioms branch_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
