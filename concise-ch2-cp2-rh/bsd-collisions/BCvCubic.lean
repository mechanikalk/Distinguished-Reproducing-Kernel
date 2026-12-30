import BCvFactor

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

/-- Expand the divided difference already used for the secant test. -/
theorem bcv_expand (w : rw_marked Q e o f M D P)
    (form : BCuQuot Q e o A x y h) (nh : BVNull Q e o p h) :
    BCvPair Q e o A p x y := by
  obtain ⟨a,l,m,g,xx,xy,yl,ma,gA⟩ := form
  obtain ⟨b,xb,_⟩ := am_total w (ad_axis w xx) y
  obtain ⟨c,yy,_⟩ := am_total w (ad_axis w yl) y
  obtain ⟨d,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have bc := ag_distrib w xy (aq_comm w xb (ad_axis w yl)) yy yl
  exact ⟨a,b,c,d,g,h,xx,xb,yy,ab,defect_assoc w ab bc (an_swap w ma),gA,nh⟩

/-- Distinct abscissas at the same cubic value force a null divided
    difference. The common constant term cancels in the comparison. -/
theorem bcv_cubic_factor (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p)
    (xt : BCvValue Q e o A B p x t) (yt : BCvValue Q e o A B p y t)
    (ne : ¬ SameRow Q x y) (form : BCuQuot Q e o A x y h) : BVNull Q e o p h := by
  obtain ⟨_,_,_,_,cx,Ax,rx,ux,vx⟩ := xt
  obtain ⟨_,_,_,_,cy,Ay,ry,uy,vy⟩ := yt
  obtain ⟨g,xg⟩ := (an_group w).reversible.onto x y
  obtain ⟨_,gh,_⟩ := am_total w (az_diff_axis w (cd_axis w hx) (cd_axis w hy) xg) h
  have gap := bcu_quot_gap w cx cy Ax Ay rx ry form xg gh
  have step := bp_sum w (an_swap w ux) (an_swap w uy) gap
  have ns := bv_blank w (bv_diff w hp vx vy step ((rc_add_zero w am_refl).mpr am_refl))
  apply bcv_cancel_gap w hp hx hy xp yp ne xg _ gh ns
  obtain ⟨_,_,_,_,xx,xy,yl,ma,gA⟩ := form
  have hm := count_mul w hy (count_add w hx hy xy) yl
  exact whole_add w (.inl (count_add w hm (count_mul w hx hx xx) ma)) hA gA

/-- In reverse, a null divided difference preserves the reading even
    if the two abscissas agree. -/
theorem bcv_cubic_back (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xt : BCvValue Q e o A B p x t) (form : BCuQuot Q e o A x y h)
    (nh : BVNull Q e o p h) : BCvValue Q e o A B p y t := by
  obtain ⟨_,_,_,_,cx,Ax,rx,ux,vx⟩ := xt
  obtain ⟨_,_,a,b,c,d,_,cy,Ay,ry,uy,_⟩ := bu_error w hA hB (.inl hy) (.inl hx)
  obtain ⟨g,xg⟩ := (an_group w).reversible.onto x y
  have hg := bpo_diff w (.inl hy) (.inl hx) (an_swap w xg)
  obtain ⟨s,gh,_⟩ := am_total w (am_star_axis w (whole_real w hg)) h
  have gap := bcu_quot_gap w cx cy Ax Ay rx ry form xg gh
  have step := bp_sum w (an_swap w ux) (an_swap w uy) gap
  have so : BVAt Q e o p s o :=
    ⟨s,an_swap w ((rc_add_zero w am_refl).mpr am_refl),bv_null_scale w hg nh gh⟩
  exact ⟨a,b,c,d,cy,Ay,ry,uy,bv_add w hp vx so step ((rc_add_zero w am_refl).mpr am_refl)⟩

#print axioms bcv_expand
#print axioms bcv_cubic_factor
#print axioms bcv_cubic_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
