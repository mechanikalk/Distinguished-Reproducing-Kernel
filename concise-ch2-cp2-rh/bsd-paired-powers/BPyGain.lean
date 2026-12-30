import BPySigns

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The sign comparison already gives s ≤ |y|. The balance then
    bounds p|x| by two copies of |y|. Cancel the common doubling
    after comparing it with two copies of q|x|. -/
theorem bpy_gain (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (hR : rc_count Q e o r) (hS : rc_count Q e o s)
    (pos : Within Q e o e q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (qs : am_mul Q e o q r v) (le : Within Q e o s v)
    (ux : am_mul Q e o p x u) (step : IntrinsicSum Q u y s)
    (large : (rc_count Q e o x ∧ Within Q e o r x) ∨
      (∃ a, rc_count Q e o a ∧ IntrinsicSum Q x a o ∧ Within Q e o r a))
    (hx : rc_count Q e o a ∧ (SameRow Q x a ∨ IntrinsicSum Q a x o))
    (hy : rc_count Q e o b ∧ (SameRow Q y b ∨ IntrinsicSum Q b y o))
    (qa : am_mul Q e o q a c) : Within Q e o c b := by
  have grp := an_group w
  have yb : Box Q e o y b := ⟨b,hy.1,bo_inside w,hy.2⟩
  have sb : Within Q e o s b := by
    rcases (bpy_signs w hp hq hR hS pos gap qs le ux step large).1 with
      ⟨_,sy⟩|⟨d,_,yd,sd⟩
    · exact within_trans w sy (bk_upper w yb)
    exact within_trans w sd (bk_upper w (be_neg w yd yb))
  obtain ⟨m,bb⟩ := grp.reversible.toProbeSum.total b b
  have cost := bq_box_diff w (be_extent w sb (be_self w hS)) yb step bb
  obtain ⟨j,_,pa⟩ := cd_mul w hp hx.1
  have jm : Within Q e o j m := by
    rcases hx.2 with xa|ax
    · exact bk_upper w (bo_box w (am_congr w ux pa am_refl xa) cost)
    exact bk_upper w (be_neg w (ag_distrib w (an_swap w ax) ux pa
      (am_zero_right w (cd_axis w hp))) cost)
  obtain ⟨t,ht,qq,tp⟩ := gap
  obtain ⟨k,_,ta⟩ := cd_mul w ht hx.1
  have kj := be_mono w hx.1 tp (aq_comm w ta (cd_axis w hx.1)) (aq_comm w pa (cd_axis w hx.1))
  obtain ⟨i,two⟩ := grp.reversible.toProbeSum.total e e
  exact be_order w (rc_succ (count_one w) two) (ri_two_live w two)
    (count_mul w hq hx.1 qa) hy.1 ((ri_double w two).mpr (ad_right w grp qq qa qa ta))
    ((ri_double w two).mpr bb) (within_trans w kj jm)

#print axioms bpy_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
