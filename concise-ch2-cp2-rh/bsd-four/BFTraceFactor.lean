import BFCandidates

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b h n q s x B C H R : X}

/-- Put H = b + B and R = 2H. The other factor C = B − b
    gives H² = Rb + q, so (H + a)² = R(b + a). -/
theorem bf_trace_factor (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o)
    (eb : IntrinsicSum Q e b x) (rb : Aligned Q e b)
    (bB : IntrinsicSum Q b B H) (bC : IntrinsicSum Q b C B)
    (CH : am_mul Q e o C H q) (rH : ZRational Q e o H) (HH : IntrinsicSum Q H H R) :
    ∃ z t, BSFactor Q e a x z ∧ Aligned Q e z ∧ am_mul Q e o R z t ∧ BSSquare Q e o a t := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  have aH := zr_axis w rH
  have aR := an_sum_axis w aH aH HH
  have ra := ad_axis w aa
  obtain ⟨g,bb⟩ := add b b
  obtain ⟨_,Hb,_⟩ := am_total w aH b
  obtain ⟨_,Hg,_⟩ := am_total w aH g
  obtain ⟨_,Rb,_⟩ := am_total w aR b
  obtain ⟨_,sq,_⟩ := am_total w aH H
  have same := grp.single (ag_distrib w bb Hb Hb Hg) (ad_right w grp HH Hb Hb Rb)
  have base := ag_distrib w (defect_assoc w bb bC bB)
    (am_move w Hg am_refl am_refl same) (aq_comm w CH aH) sq
  obtain ⟨z,ba⟩ := add b a
  obtain ⟨y,hy⟩ := add H a
  obtain ⟨_,Ha,_⟩ := am_total w aH a
  obtain ⟨_,Ra,_⟩ := am_total w aR a
  obtain ⟨t,Rz,_⟩ := am_total w aR z
  have law := bs_expand (x:=t) w sq aa Ha hy (ro_back w base qs) (ad_right w grp HH Ha Ha Ra)
  exact ⟨z,t,⟨b,eb,ba⟩,an_sum_axis w rb ra ba,Rz,
    y,bs_add w (bs_rat w a rH) (bs_gen w ra) hy,law.mpr (ag_distrib w ba Rb Ra Rz)⟩

/-- The two products R D(x) and h D(n) are squares. If R is h
    times a rational square, their common factor Rh is also a square. -/
theorem bf_trace_agree (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (rh : ZRational Q e o h) (nh : ¬ SameRow Q h o) (nR : ¬ SameRow Q R o)
    (six : BFBy Q e o h R)
    (left : ∃ z t, BSFactor Q e a x z ∧ Aligned Q e z ∧ am_mul Q e o R z t ∧ BSSquare Q e o a t)
    (right : ∃ z t, BSFactor Q e a n z ∧ Aligned Q e z ∧ am_mul Q e o h z t ∧ BSSquare Q e o a t) :
    BSAgree Q e o a x n := by
  obtain ⟨z,⟨l,rl,ll⟩,hz⟩ := six
  obtain ⟨v,p,xv,rv,Rv,u,hu,uu⟩ := left
  obtain ⟨y,t,ny,_,hy,m,hm,mm⟩ := right
  have ah := zr_axis w rh
  obtain ⟨_,hh,_⟩ := am_total w ah h
  obtain ⟨d,hl,_⟩ := am_total w ah l
  obtain ⟨j,hR,_⟩ := am_total w ah R
  have square : BSSquare Q e o a j :=
    ⟨d,bs_rat w a (zr_mul w rh rl hl),rr_square_product w hh ll hl (am_compose w hh hz hR)⟩
  obtain ⟨c,vy,_⟩ := am_total w rv y
  obtain ⟨_,pt,_⟩ := am_total w (am_closed w Rv rv) t
  obtain ⟨g,um,_⟩ := am_total w (ad_axis w uu) m
  have prod := aq_quad w Rv hy (aq_comm w hR (ad_axis w Rv)) vy pt
  exact ⟨v,y,c,xv,ny,vy,(bs_strip w aa rs na (aq_live w hR nh nR) square prod).mp
    ⟨g,bs_mul w aa rs hu hm um,rr_square_product w uu mm um pt⟩⟩

#print axioms bf_trace_factor
#print axioms bf_trace_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
