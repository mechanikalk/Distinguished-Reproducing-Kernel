import BHsWhole
import BHsSquare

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

/-- For a rational value a/d, read the single whole square d*a.
    The equation (d*y)^2 = d*a forces d*y itself to be whole. -/
theorem bhs_root (w : rw_marked Q e o f M D P) (hr : ZRational Q e o r) :
    (∃ y, ZRational Q e o y ∧ am_mul Q e o y y r) ∨
    ¬ (∃ y, ZRational Q e o y ∧ am_mul Q e o y y r) := by
  obtain ⟨d,a,hd,nd,ha,dr⟩ := hr
  obtain ⟨b,da,_⟩ := am_total w (cd_axis w hd) a
  obtain ⟨l,_,dd⟩ := cd_mul w hd hd
  have lr := am_compose w dd dr da
  have hb := whole_mul w (.inl hd) ha da
  rcases bhs_square w hb with ⟨x,hx,xx⟩ | no
  · obtain ⟨y,dy⟩ := by_div w (cd_axis w hd) nd x
    have hy : ZRational Q e o y := ⟨d,x,hd,nd,hx,dy⟩
    obtain ⟨u,yy,_⟩ := am_total w (zr_axis w hy) y
    obtain ⟨v,lu,_⟩ := am_total w (cd_axis w (count_mul w hd hd dd)) u
    have vb := am_congr w (aq_quad w dd yy dy dy lu) xx am_refl am_refl
    exact .inl ⟨y,hy,am_move w yy am_refl am_refl ((am_cancel w (aq_live w dd nd nd) lu lr).mpr vb)⟩
  right
  rintro ⟨y,hy,yy⟩
  obtain ⟨x,dy,_⟩ := am_total w (cd_axis w hd) y
  have xx := aq_quad w dd yy dy dy lr
  exact no ⟨x,bhs_whole w (zr_mul w (zr_whole w (.inl hd)) hy dy) hb xx,xx⟩

/-- Deciding whether an abscissa carries a point needs no supplied ordinate. -/
theorem bhs_live (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hx : ZRational Q e o x) :
    BULive Q e o A B x ∨ ¬ BULive Q e o A B x := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨r,⟨l,xx,xl⟩,_⟩ := denominator_cube w (zr_axis w hx)
  obtain ⟨s,Ax,_⟩ := am_total w (zr_axis w (zr_whole w hA)) x
  obtain ⟨t,rs⟩ := plus r s
  obtain ⟨u,tB⟩ := plus t B
  have hr := zr_mul w hx (zr_mul w hx hx xx) xl
  have ht := zr_add w hr (zr_mul w (zr_whole w hA) hx Ax) rs
  rcases bhs_root w (zr_add w ht (zr_whole w hB) tB) with ⟨y,hy,yy⟩ | no
  · exact .inl ⟨y,hx,hy,r,s,t,u,u,⟨l,xx,xl⟩,Ax,rs,tB,yy,(rc_add_zero w am_refl).mpr am_refl⟩
  right
  rintro ⟨y,_,hy,a,b,c,d,v,⟨m,xm,ma⟩,ab,ac,cd,yy,vd⟩
  have ar := am_congr w ma xl am_refl (am_congr w xm xx am_refl am_refl)
  have bs := am_congr w ab Ax am_refl am_refl
  have ct := grp.single ((ag_rows w ar bs am_refl).mp ac) rs
  have du := grp.single ((ag_rows w ct am_refl am_refl).mp cd) tB
  exact no ⟨y,hy,am_move w yy am_refl am_refl (am_trans ((rc_add_zero w am_refl).mp vd) du)⟩

#print axioms bhs_root
#print axioms bhs_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
