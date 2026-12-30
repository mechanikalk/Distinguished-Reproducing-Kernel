import BCvGainStep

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

/-- On n = p m the cost after doubling is 2 u n + 2 (u i + v) m
    where v = u+1. Once the last multiplier fits in p, the cost
    fits in (u+v) n. -/
theorem bcv_gain_size (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (pm : am_mul Q e o p m n)
    (hi : rc_count Q e o i) (hu : rc_count Q e o u) (uv : IntrinsicSum Q u e v)
    (ui : am_mul Q e o u i t) (tv : IntrinsicSum Q t v g)
    (twice : IntrinsicSum Q g g j) (big : Within Q e o j p)
    (pu : IntrinsicSum Q p i r) (ur : am_mul Q e o u r l)
    (lv : IntrinsicSum Q l v s) (sm : am_mul Q e o s m b)
    (bb : IntrinsicSum Q b b c) (sum : IntrinsicSum Q u v d)
    (dn : am_mul Q e o d n k) : Within Q e o c k := by
  have grp := an_group w
  have hv := rc_succ hu uv
  have hg := count_add w (count_mul w hu hi ui) hv tv
  obtain ⟨_,_,up⟩ := cd_mul w hu hp
  have cost := az_rotate w (ag_distrib w pu up ui ur) tv lv
  obtain ⟨a,_,un⟩ := cd_mul w hu hn
  obtain ⟨_,_,vn⟩ := cd_mul w hv hn
  obtain ⟨_,_,gm⟩ := cd_mul w hg hm
  obtain ⟨_,_,jm⟩ := cd_mul w (count_add w hg hg twice) hm
  have chunk := ad_right w grp cost (am_compose w up pm un) gm sm
  obtain ⟨_,aa⟩ := grp.reversible.toProbeSum.total a a
  have low := bp_grid w chunk chunk bb aa (ad_right w grp twice gm gm jm)
  have high := defect_assoc w aa (ad_right w grp uv un am_one_left vn)
    (ad_right w grp sum un vn dn)
  have rm := cd_axis w hm
  exact bds_harmonic_add w (bo_inside w)
    (be_mono w hm big (aq_comm w jm rm) (aq_comm w pm rm)) low high

#print axioms bcv_gain_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
