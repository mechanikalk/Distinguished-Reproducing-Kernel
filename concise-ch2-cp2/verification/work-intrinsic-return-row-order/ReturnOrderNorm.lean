import ReturnOrderProduct

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- Squared norm of x + i y, directly in the scalar row operations. -/
theorem ro_norm_sum (w : rw_marked Q e o f M D P)
    (sx : am_star Q e o x x) (sy : am_star Q e o y y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (s : IntrinsicSum Q a b c) (ij : am_star Q e o i j)
    (neg : IntrinsicSum Q i j o) (inv : am_mul Q e o i j e)
    (iy : am_mul Q e o i y u) (jy : am_mul Q e o j y v)
    (xu : IntrinsicSum Q x u z) (xv : IntrinsicSum Q x v t) :
    am_star Q e o z t ∧ am_mul Q e o z t c := by
  have rx := am_star_axis w sx
  have ry := am_star_axis w sy
  have ri := ad_axis w iy
  have sv := am_anti w ij sy iy (ah_reverse w ry jy)
  have st := ap_star_add w sx sv xu xv
  obtain ⟨d,iv,_⟩ := am_total w ri v
  have vy := am_move w iv am_refl am_refl (am_rev (am_assoc w inv jy am_one_left iv))
  have uv := am_compose w (ah_reverse w ry iy) vy yy
  obtain ⟨h,xu',_⟩ := am_total w rx u
  obtain ⟨k,xv',_⟩ := am_total w rx v
  have vu := an_swap w (ad_right w (an_group w) neg iy jy am_zero_left)
  have kh := ag_distrib w vu xv' xu' (am_zero_right w rx)
  obtain ⟨l,zt,_⟩ := am_total w (am_star_axis w st) t
  have ao := ((an_group w).reversible.zero (ra_origin w) a).2
  have ab := az_expand w xu xv zt xx xv' (ah_reverse w (am_star_axis w sv) xu') uv kh ao
  exact ⟨st,am_move w zt am_refl am_refl ((an_group w).single ab s)⟩

theorem ro_add (w : rw_marked Q e o f M D P)
    (a1 : ro_real_square Q e o a) (b1 : ro_real_square Q e o b)
    (s : IntrinsicSum Q a b c) : ro_real_square Q e o c := by
  obtain ⟨x,sx,xx⟩ := a1
  obtain ⟨y,sy,yy⟩ := b1
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨i,j,_,_,_,_,inv,_,_,ij,neg,_⟩ := an_quarter w en
  obtain ⟨u,iy,_⟩ := am_total w (am_star_axis w ij) y
  obtain ⟨v,jy,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) y
  obtain ⟨_,xu⟩ := g.reversible.total x u
  obtain ⟨_,xv⟩ := g.reversible.total x v
  obtain ⟨st,m⟩ := ro_norm_sum w sx sy xx yy s ij neg inv iy jy xu xv
  exact rr_norm w st m

theorem ro_diag (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o x x a) : ro_real_square Q e o a := by
  obtain ⟨c,d,y,rc,rd,df,s⟩ := av_coordinates w x
  obtain ⟨i,_,ci,_⟩ := am_star_total w rc
  obtain ⟨j,_,dj,_⟩ := am_star_total w rd
  obtain ⟨u,m,_⟩ := am_total w rc i
  obtain ⟨v,n,_⟩ := am_total w rd j
  obtain ⟨b,t⟩ := (an_group w).reversible.total u v
  exact ro_transport w (ro_add w (rr_norm w ci m) (rr_norm w dj n) t)
    (ap_unique w (ap_formula w s df s df ci dj m n t) p)

#print axioms ro_norm_sum
#print axioms ro_add
#print axioms ro_diag
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
