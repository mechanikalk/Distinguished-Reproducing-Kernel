import OPShiftDiagonal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Reversing both factors leaves their square on the same row. -/
theorem op_count_leg (w : rw_marked Q e o f M D P)
    (hu : Whole Q e o u) (uu : am_mul Q e o u u x) :
    ∃ a, rc_count Q e o a ∧ am_mul Q e o a a x := by
  rcases hu with h|⟨a,ha,au⟩
  · exact ⟨u,h,uu⟩
  obtain ⟨t,_,aa⟩ := cd_mul w ha ha
  obtain ⟨v,av,_⟩ := am_total w (cd_axis w ha) u
  have tv := ag_distrib w au aa av (am_zero_right w (cd_axis w ha))
  have vx := ad_right w (an_group w) au av uu am_zero_left
  exact ⟨a,ha,am_move w aa am_refl am_refl (an_unique w (an_swap w tv) vx)⟩

/-- Equal legs give an even sum. If the larger leg were the unit,
    the smaller one would be zero and the sum would be the unit. -/
theorem op_leg_bounds (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p e)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ba : Within Q e o b a)
    (aa : am_mul Q e o a a x) (bb : am_mul Q e o b b y) (xy : IntrinsicSum Q x y p) :
    Smaller Q e o b a ∧ Smaller Q e o e a ∧ (CountCover Q e o p → ¬ SameRow Q b o) := by
  obtain ⟨k,hk,bk⟩ := ba
  have nk : ¬ SameRow Q k o := by
    intro ko
    have same := (rc_add_zero w ko).mp bk
    have yx := am_congr w bb aa same same
    exact odd ⟨x,count_mul w ha ha aa,(ri_double w two).mpr
      ((ag_rows w am_refl yx am_refl).mp xy)⟩
  obtain ⟨h,hh,he⟩ := (rc_cases hk).resolve_left nk
  obtain ⟨r,bh⟩ := (an_group w).reversible.toProbeSum.total b h
  have re := (rc_add_step w he bh).mp bk
  have xp : SameRow Q b o → SameRow Q x p := fun bo =>
    (rc_add_zero w ((am_zero w bb).mpr (.inl bo))).mp xy
  have nr : ¬ SameRow Q r o := by
    intro ro
    have bo := (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hh)
      ((ag_rows w am_refl am_refl ro).mp bh)).1
    have ea := (rc_add_zero w ro).mp (an_swap w re)
    exact ne (am_trans (am_rev (xp bo)) (am_congr w aa am_one_left (am_rev ea) (am_rev ea)))
  have big : Smaller Q e o e a := ⟨r,count_add w hb hh bh,nr,an_swap w re⟩
  refine ⟨⟨k,hk,nk,bk⟩,big,?_⟩
  intro cover bo
  have notUnit : ¬ SameRow Q a e := fun ae => read_no_back w big
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ae⟩
  have ap := am_move w aa am_refl am_refl (xp bo)
  have hp := count_mul w ha ha ap
  have na : ¬ SameRow Q a o := fun ao => by
    obtain ⟨i,hi,_,ei⟩ := big
    exact am_one_live w (ro_proper w (roc_nonnegative w (count_one w)) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl ao).mp ei)).1
  rcases cover.2.2 a ha ((count_image_order w hp).mp ⟨a,ha,ap⟩) with back|top
  · have same := cd_antisymm w (show CountDvd Q e o a p from ⟨a,ha,ap⟩) (back (cd_self w ha))
    exact notUnit ((am_cancel w na ap (am_one_right w (cd_axis w ha))).mpr (am_rev same))
  exact notUnit ((count_image_top w ha).mp top)

/-- Normalize the signs and order the coordinates of an odd nonunit
    sum of squares. An immediate image also excludes a zero smaller leg. -/
theorem op_ordered_legs (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (sq : SignedSquares Q e o p) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p e) :
    ∃ a b x y, rc_count Q e o a ∧ rc_count Q e o b ∧ Smaller Q e o b a ∧
      Smaller Q e o e a ∧ am_mul Q e o a a x ∧ am_mul Q e o b b y ∧ IntrinsicSum Q x y p ∧
      (CountCover Q e o p → ¬ SameRow Q b o) := by
  obtain ⟨u,v,x,y,hu,hv,uu,vv,xy⟩ := sq
  obtain ⟨a,ha,aa⟩ := op_count_leg w hu uu
  obtain ⟨b,hb,bb⟩ := op_count_leg w hv vv
  rcases rc_distance w hb ha with ⟨k,hk,bk|ak⟩
  · obtain ⟨ba,ea,live⟩ := op_leg_bounds w two odd ne ha hb ⟨k,hk,bk⟩ aa bb xy
    exact ⟨a,b,x,y,ha,hb,ba,ea,aa,bb,xy,live⟩
  have yx := an_swap w xy
  obtain ⟨ab,eb,live⟩ := op_leg_bounds w two odd ne hb ha ⟨k,hk,ak⟩ bb aa yx
  exact ⟨b,a,y,x,hb,ha,ab,eb,bb,aa,yx,live⟩

#print axioms op_count_leg
#print axioms op_leg_bounds
#print axioms op_ordered_legs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
