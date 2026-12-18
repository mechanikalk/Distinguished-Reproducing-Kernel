import RHQuarterGram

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

variable {g h : X} {a' b' x' y' u' v' : X}

/-- Conjugating a row sum sends both coefficients and inputs to
    their adjoints. The two factors in each product are reversed. -/
theorem quarter_row_star (w : rw_marked Q e o f M D P)
    (row : Combination Q e o x y a b u)
    (xa : am_star Q e o x x') (ya : am_star Q e o y y')
    (aa : am_star Q e o a a') (ba : am_star Q e o b b')
    (ua : am_star Q e o u u') :
    Combination Q e o a' b' x' y' u' := by
  obtain ⟨p,q,xp,yq,pq⟩ := row
  obtain ⟨c,ac,_⟩ := am_total w (am_star_axis w (am_star_rev w aa)) x'
  obtain ⟨d,bd,_⟩ := am_total w (am_star_axis w (am_star_rev w ba)) y'
  obtain ⟨t,cd⟩ := (an_group w).reversible.toProbeSum.total c d
  have ut := ap_star_add w (am_anti w xa aa xp ac) (am_anti w ya ba yq bd) pq cd
  exact ⟨c,d,ac,bd,(ag_rows w am_refl am_refl (am_star_congr w ut ua am_refl)).mp cd⟩

/-- Read the two norms using exactly the two components of L(x,y). -/
theorem quarter_matrix_rows (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ry : Aligned Q e y)
    (pair : QuarterPair Q e o i d h x y t) :
    ∃ u v a b, MatrixPair Q e o d i e h x y u v ∧
      NormAt Q e o u a ∧ NormAt Q e o v b ∧ IntrinsicSum Q a b t := by
  obtain ⟨a,b,_,⟨p,u,dx,py,ua⟩,ix,⟨q,v,hy,qi,vb⟩,ab⟩ := pair
  exact ⟨u,v,a,b,⟨⟨p,y,aq_comm w dx rx,am_one_right w ry,py⟩,
    ⟨_,q,aq_comm w ix rx,aq_comm w hy ry,an_swap w qi⟩⟩,ua,vb,ab⟩

/-- The squared norm of L(x,y) is the actual quadratic form on (x,y)
    evaluated against L* applied to the two output coordinates. -/
theorem quarter_form (w : rw_marked Q e o f M D P)
    (ij : am_star Q e o i j) (dd : am_star Q e o d d) (hh : am_star Q e o h h)
    (first : MatrixPair Q e o d i e h x y u v)
    (second : MatrixPair Q e o d e j h u v p q)
    (ua : NormAt Q e o u a) (vb : NormAt Q e o v b)
    (ab : IntrinsicSum Q a b t) :
    ∃ r s, am_star Q e o x r ∧ am_star Q e o y s ∧ Combination Q e o p q r s t := by
  obtain ⟨_,_,xd,ye,_⟩ := id first.1
  obtain ⟨r,rr,xr,_⟩ := am_star_total w (ad_axis w xd)
  obtain ⟨s,rs,ys,_⟩ := am_star_total w (ad_axis w ye)
  obtain ⟨u',uu,au⟩ := ua
  obtain ⟨v',vv,bv⟩ := vb
  have left := quarter_row_star w first.1 xr ys dd am_star_one uu
  have right := quarter_row_star w first.2 xr ys ij hh vv
  exact ⟨r,s,xr,ys,matrix_row_combine w rr rs left right second.1 second.2 ⟨a,b,au,bv,ab⟩⟩

/-- For every input the matrix of measured Gram entries acts by the
    composed map, and its quadratic reading equals the sum of squares. -/
theorem quarter_action (w : rw_marked Q e o f M D P)
    (dd : am_star Q e o d d) (hh : am_star Q e o h h)
    (gram : QuarterGram Q e o i d h j a c b g)
    (rx : Aligned Q e x) (ry : Aligned Q e y)
    (pair : QuarterPair Q e o i d h x y t) :
    ∃ u v p q r s, MatrixPair Q e o d i e h x y u v ∧
      MatrixPair Q e o d e j h u v p q ∧ MatrixPair Q e o a c b g x y p q ∧
      am_star Q e o x r ∧ am_star Q e o y s ∧ Combination Q e o p q r s t := by
  obtain ⟨u,v,_,_,first,ua,vb,ab⟩ := quarter_matrix_rows w rx ry pair
  obtain ⟨p,q,product⟩ := matrix_total w rx ry a c b g
  have second := quarter_gram_apply w dd hh gram first product
  obtain ⟨r,s,xr,ys,value⟩ := quarter_form w gram.1 dd hh first second ua vb ab
  exact ⟨u,v,p,q,r,s,first,second,product,xr,ys,value⟩

#print axioms quarter_row_star
#print axioms quarter_matrix_rows
#print axioms quarter_form
#print axioms quarter_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
