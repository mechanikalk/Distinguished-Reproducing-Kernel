import BPtGap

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

/-- Scale the same signed entry down without choosing its sign. -/
theorem bpt_scale (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (dp : Within Q e o d p) (hv : Whole Q e o v) (hs : rc_count Q e o s)
    (dv : am_mul Q e o d v x) (pv : am_mul Q e o p v y)
    (box : Box Q e o y s) : Box Q e o x s := by
  obtain ⟨t,dy,_⟩ := am_total w (cd_axis w hd) y
  obtain ⟨u,_,ds⟩ := cd_mul w hd hs
  obtain ⟨l,_,ps⟩ := cd_mul w hp hs
  have ul := be_mono w hs dp (aq_comm w ds (cd_axis w hs)) (aq_comm w ps (cd_axis w hs))
  exact be_drop w hp np hs (whole_mul w (.inl hd) hv dv)
    (packet_commute w dv pv dy) ps
    (be_extent w ul (bq_box_mul w (be_self w hd) box dy ds))

/-- If the prime is at least four times the ordinate, doubling
    the actual position gap in row units covers the prime. -/
theorem bpt_wide (w : rw_marked Q e o f M D P)
    (gap : BPtGap Q e o A B h F G c p a n d)
    (cc : IntrinsicSum Q c c l) (ll : IntrinsicSum Q l l t)
    (tp : Within Q e o t p) (two : IntrinsicSum Q e e j)
    (jd : am_mul Q e o j d u) : Within Q e o p u := by
  have ld := bpt_exact w gap cc
  have bound := be_skip w ll (an_swap w ld) tp
  exact bds_harmonic_add w bound (bo_inside w) ld ((ri_double w two).mp jd)

#print axioms bpt_scale
#print axioms bpt_wide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
