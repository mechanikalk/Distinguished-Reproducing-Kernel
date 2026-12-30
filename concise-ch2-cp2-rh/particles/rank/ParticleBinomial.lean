import ParticlePlaneTerms

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}

/-- Group the square into H + J and twice the mixed term I.
    Multiplying by x + y gives the two cubic pairs A + 3C
    and 3B + D. The expansion requires no division. -/
theorem particle_binomial_parity (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sum : IntrinsicSum Q x y z) (zz : am_mul Q e o z z p) (zzz : am_mul Q e o z p q)
    (xx : am_mul Q e o x x H) (xy : am_mul Q e o x y I) (yy : am_mul Q e o y y J)
    (ri : am_mul Q e o r I R)
    (xh : am_mul Q e o x H A) (yh : am_mul Q e o y H B)
    (xj : am_mul Q e o x J C) (yj : am_mul Q e o y J D)
    (tb : am_mul Q e o t B U) (tc : am_mul Q e o t C V) :
    ∃ s u v, IntrinsicSum Q H J s ∧ IntrinsicSum Q s R p ∧
      IntrinsicSum Q A V u ∧ IntrinsicSum Q U D v ∧ IntrinsicSum Q u v q := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have rx := ad_axis w xx
  have ry := ad_axis w yy
  have rr := ad_axis w ri
  have yx := aq_comm w xy ry
  obtain ⟨_,xz,_⟩ := am_total w rx z
  obtain ⟨_,yz,_⟩ := am_total w ry z
  obtain ⟨s,hj⟩ := add H J
  have sp := raq_medial w (ag_distrib w sum xx xy xz) (an_swap w (ag_distrib w sum yx yy yz))
    hj ((ri_double w two).mp ri) (ad_right w law sum xz yz zz)
  -- xI = yH and yI = xJ put the repeated products on the opposite sides.
  obtain ⟨b,rb,_⟩ := am_total w rr B
  obtain ⟨c,rc,_⟩ := am_total w rr C
  have xr := raq_cross w ri (raq_cross w yx xx yh) rb
  have yr := raq_cross w ri (raq_cross w xy yy xj) rc
  obtain ⟨l,xs,_⟩ := am_total w rx s
  obtain ⟨m,ys,_⟩ := am_total w ry s
  obtain ⟨_,xp,_⟩ := am_total w rx p
  obtain ⟨_,yp,_⟩ := am_total w ry p
  obtain ⟨u,lc⟩ := add l c
  obtain ⟨v,bm⟩ := add b m
  have av := az_rotate w (ag_distrib w hj xh xj xs)
    (ad_right w law (an_swap w three) am_one_left rc tc) lc
  have ud := particle_regroup w (ad_right w law three rb am_one_left tb)
    (ag_distrib w hj yh yj ys) bm
  exact ⟨s,u,v,hj,sp,av,ud,raq_medial w (ag_distrib w sp xs xr xp)
    (an_swap w (ag_distrib w sp ys yr yp)) lc bm (ad_right w law sum xp yp zzz)⟩

/-- The first three powers of the recovered pairing use the two,
    three and four plane terms respectively. The middle factors
    arise from the repeated products in the two parity sums. -/
theorem particle_binomial (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : PlaneTerms Q e o a b A B C D E F G)
    (right : PlaneTerms Q e o u v H I J N R S T)
    (au : am_mul Q e o a u x) (bv : am_mul Q e o b v y) (sum : IntrinsicSum Q x y z)
    (zz : am_mul Q e o z z p) (zzz : am_mul Q e o z p q)
    (rj : am_mul Q e o r I i) (tl : am_mul Q e o t R j) (tm : am_mul Q e o t S k) :
    Blend Q e o a b o o u v o o z ∧ Blend Q e o A B C o H i J o p ∧
      Blend Q e o D E F G N j k T q := by
  obtain ⟨aa,ab,bb,aA,bA,aC,bC⟩ := left
  obtain ⟨uu,uv,vv,uH,vH,uJ,vJ⟩ := right
  obtain ⟨X₁,ah,_⟩ := am_total w (am_closed w aa (ad_axis w aa)) H
  obtain ⟨X₂,bi,_⟩ := am_total w (am_closed w ab (ad_axis w bb)) I
  obtain ⟨X₃,cj,_⟩ := am_total w (am_closed w bb (ad_axis w bb)) J
  obtain ⟨Y₂,bi',_⟩ := am_total w (ad_axis w bi) i
  have xx := aq_quad w aa uu au au ah
  have xy := aq_quad w ab uv au bv bi
  have yy := aq_quad w bb vv bv bv cj
  obtain ⟨_,dn,_⟩ := am_total w (am_closed w aA (ad_axis w ah)) N
  obtain ⟨_,er,_⟩ := am_total w (am_closed w bA (ad_axis w ah)) R
  obtain ⟨_,fs,_⟩ := am_total w (am_closed w aC (ad_axis w cj)) S
  obtain ⟨_,gt,_⟩ := am_total w (am_closed w bC (ad_axis w cj)) T
  obtain ⟨_,ej,_⟩ := am_total w (ad_axis w er) j
  obtain ⟨_,fk,_⟩ := am_total w (ad_axis w fs) k
  obtain ⟨s,l,h,xx',sp,av,ud,lh⟩ := particle_binomial_parity w two three sum zz zzz
    xx xy yy (raq_cross w bi rj bi')
    (aq_quad w aA uH au ah dn) (aq_quad w bA vH bv ah er)
    (aq_quad w aC uJ au cj fs) (aq_quad w bC vJ bv cj gt)
    (raq_cross w er tl ej) (raq_cross w fs tm fk)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨x,y,o,o,x,y,au,bv,am_zero_left,am_zero_left,(zero x).2,(zero y).2,sum⟩,
    ⟨X₁,Y₂,X₃,o,s,Y₂,ah,bi',cj,am_zero_left,xx',(zero Y₂).2,sp⟩,
    ⟨_,_,_,_,l,h,dn,ej,fk,gt,av,ud,lh⟩⟩

#print axioms particle_binomial_parity
#print axioms particle_binomial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
