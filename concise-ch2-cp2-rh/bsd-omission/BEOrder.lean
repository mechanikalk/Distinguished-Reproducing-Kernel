import BEBase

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

theorem be_mono (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (xy : Within Q e o x y)
    (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v) : Within Q e o u v := by
  obtain ⟨b,hb,xb⟩ := xy
  obtain ⟨d,hd,ab⟩ := cd_mul w ha hb
  exact ⟨d,hd,ag_distrib w xb ax ab ay⟩

theorem be_order (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (px : am_mul Q e o p x u) (py' : am_mul Q e o p y v)
    (uv : Within Q e o u v) : Within Q e o x y := by
  obtain ⟨d,hd,xd|yd⟩ := rc_distance w hx hy
  · exact ⟨d,hd,xd⟩
  have vu := be_mono w hp ⟨d,hd,yd⟩ py' px
  have xy := (am_cancel w np px py').mpr (count_bound_antisymm w uv vu)
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xy⟩

theorem be_both (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : Within Q e o x y) (xx : am_mul Q e o x x u)
    (yy : am_mul Q e o y y v) : Within Q e o u v := by
  obtain ⟨t,_,xt⟩ := cd_mul w hx hy
  exact within_trans w (be_mono w hx xy xx xt)
    (be_mono w hy xy (aq_comm w xt (cd_axis w hy)) yy)

theorem be_extent (w : rw_marked Q e o f M D P)
    (xy : Within Q e o x y) (box : Box Q e o u x) : Box Q e o u y := by
  obtain ⟨a,ha,ax,s⟩ := box
  exact ⟨a,ha,within_trans w ax xy,s⟩

theorem be_self (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) :
    Box Q e o x x := ⟨x,hx,bo_inside w,.inl am_refl⟩

theorem be_pos (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (np : ¬ SameRow Q p o) : Within Q e o e p := by
  obtain ⟨d,hd,dp⟩ := (rc_cases hp).resolve_left np
  exact ⟨d,hd,an_swap w dp⟩

theorem be_drop (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (np : ¬ SameRow Q p o) (hy : rc_count Q e o y) (hu : Whole Q e o u)
    (pu : am_mul Q e o p u x) (py' : am_mul Q e o p y v)
    (box : Box Q e o x v) : Box Q e o u y := by
  obtain ⟨b,hb,bv,sign⟩ := box
  obtain ⟨a,ha,ua|au⟩ : ∃ a, rc_count Q e o a ∧ (SameRow Q u a ∨ IntrinsicSum Q a u o) := by
    rcases hu with hu|⟨a,ha,au⟩
    · exact ⟨u,hu,.inl am_refl⟩
    exact ⟨a,ha,.inr au⟩
  · have pa := am_move w pu am_refl ua am_refl
    exact ⟨a,ha,be_order w hp np ha hy pa py' (bk_upper w ⟨b,hb,bv,sign⟩),.inl ua⟩
  obtain ⟨c,hc,pa⟩ := cd_mul w hp ha
  have cx := ag_distrib w au pa pu (am_zero_right w (cd_axis w hp))
  have cb : Within Q e o c b := by
    rcases sign with xb|bx
    · have co := (ro_proper w (roc_nonnegative w hc)
        (roc_nonnegative w (count_move w hb (am_rev xb))) cx).1
      exact ⟨b,hb,an_swap w ((rc_add_zero w co).mpr am_refl)⟩
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      ((an_group w).cancel (an_swap w cx) (an_swap w bx) am_refl)⟩
  exact ⟨a,ha,be_order w hp np ha hy pa py' (within_trans w cb bv),.inr au⟩

theorem be_neg (w : rw_marked Q e o f M D P) (xy : IntrinsicSum Q x y o)
    (box : Box Q e o x a) : Box Q e o y a := by
  obtain ⟨b,hb,ba,xb|bx⟩ := box
  · exact ⟨b,hb,ba,.inr ((ag_rows w xb am_refl am_refl).mp xy)⟩
  exact ⟨b,hb,ba,.inl (an_unique w xy (an_swap w bx))⟩

theorem be_plus (w : rw_marked Q e o f M D P)
    (l : Box Q e o x a) (r : Box Q e o y b) (xy : IntrinsicSum Q x y z)
    (ab : IntrinsicSum Q a b c) : Box Q e o z c := by
  obtain ⟨u,yu⟩ := (an_group w).reversible.onto y o
  exact bq_box_diff w l (be_neg w yu r) (ro_back w xy yu) ab

#print axioms be_mono
#print axioms be_order
#print axioms be_both
#print axioms be_extent
#print axioms be_self
#print axioms be_pos
#print axioms be_drop
#print axioms be_neg
#print axioms be_plus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
