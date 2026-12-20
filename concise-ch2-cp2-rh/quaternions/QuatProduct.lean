import QuatAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C D₁ E F G H I J K L N R S T U V W Y Z : X}

/-- Two scalar comparisons for the two coefficients of a composite. -/
def QuatMul (Q : X → X → Prop) (e o a b c d u v : X) : Prop :=
  ∃ g h p q r s, am_star Q e o c g ∧ am_star Q e o d h ∧
    am_mul Q e o a c p ∧ am_mul Q e o b h q ∧ am_mul Q e o a d r ∧
    am_mul Q e o b g s ∧ IntrinsicSum Q u q p ∧ IntrinsicSum Q r s v

theorem quat_mul_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d) :
    ∃ u v, Aligned Q e u ∧ Aligned Q e v ∧ QuatMul Q e o a b c d u v := by
  obtain ⟨g,rg,cg,_⟩ := am_star_total w rc
  obtain ⟨h,rh,dh,_⟩ := am_star_total w rd
  obtain ⟨p,ac,_⟩ := am_total w ra c
  obtain ⟨q,bh,_⟩ := am_total w rb h
  obtain ⟨r,ad,_⟩ := am_total w ra d
  obtain ⟨s,bg,_⟩ := am_total w rb g
  obtain ⟨u,ru,uq,_⟩ := ah_subtract w (am_closed w ac rc) (am_closed w bh rh)
  obtain ⟨v,rv,rs,_⟩ := ah_sum w (am_closed w ad rd) (am_closed w bg rg)
  exact ⟨u,v,ru,rv,g,h,p,q,r,s,cg,dh,ac,bh,ad,bg,uq,rs⟩

theorem quat_mul_move (w : rw_marked Q e o f M D P)
    (p : QuatMul Q e o a b c d u v) (ux : SameRow Q u x) (vy : SameRow Q v y) :
    QuatMul Q e o a b c d x y := by
  obtain ⟨g,h,i,q,r,s,cg,dh,ac,bh,ad,bg,uq,rs⟩ := p
  exact ⟨g,h,i,q,r,s,cg,dh,ac,bh,ad,bg,(ag_rows w ux am_refl am_refl).mp uq,
    (ag_rows w am_refl am_refl vy).mp rs⟩

theorem quat_mul_axes (w : rw_marked Q e o f M D P) (p : QuatMul Q e o a b c d u v) :
    Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
      Aligned Q e u ∧ Aligned Q e v := by
  obtain ⟨_,_,_,_,_,_,cg,dh,ac,bh,ad,bg,uq,rs⟩ := p
  have rc := am_star_axis w cg
  have rd := am_star_axis w dh
  exact ⟨ad_axis w ac,ad_axis w bh,rc,rd,
    az_diff_axis w (am_closed w bh (am_star_axis w (am_star_rev w dh))) (am_closed w ac rc)
      (an_swap w uq),
    an_sum_axis w (am_closed w ad rd) (am_closed w bg (am_star_axis w (am_star_rev w cg))) rs⟩

/-- Expand J applied to the inner output. The sign comes from taking
    the perpendicular twice, and the two conjugates come from scaling area. -/
theorem quat_compose (w : rw_marked Q e o f M D P)
    (p : QuatMul Q e o a b c d u v) (xy : QuatAct Q e o f c d x y)
    (yz : QuatAct Q e o f a b y z) : QuatAct Q e o f u v x z := by
  obtain ⟨ra,rb,_,_,ru,rv⟩ := quat_mul_axes w p
  obtain ⟨g,h,p,q,r,s,cg,dh,ac,bh,ad,bg,uq,rs⟩ := p
  obtain ⟨t,i,j,xt,cx,dt,ij⟩ := xy
  obtain ⟨l,m,n,yl,ay,bl,mn⟩ := yz
  have law := an_group w
  obtain ⟨k,tk⟩ := quat_j_total w t
  obtain ⟨A,gt,_⟩ := am_total w (am_star_axis w (am_star_rev w cg)) t
  obtain ⟨B,hk,_⟩ := am_total w (am_star_axis w (am_star_rev w dh)) k
  obtain ⟨C,AB⟩ := law.reversible.toProbeSum.total A B
  have yc : QuatJ Q e o f y C := fun hit => quat_j_add w (quat_j_scale w xt cg cx gt) (quat_j_scale w tk dh dt hk) ij AB hit
  have bc := am_move w bl am_refl (quat_j_congr w yl yc am_refl) am_refl
  obtain ⟨E,ai,_⟩ := am_total w ra i
  obtain ⟨F,aj,_⟩ := am_total w ra j
  obtain ⟨G,bA,_⟩ := am_total w rb A
  obtain ⟨H,bB,_⟩ := am_total w rb B
  obtain ⟨U,ux,_⟩ := am_total w ru x
  obtain ⟨V,vt,_⟩ := am_total w rv t
  have qk := am_compose w bh hk bB
  have rq := ad_axis w qk
  obtain ⟨I,qx,_⟩ := am_total w rq x
  have ui := ad_right w law uq ux qx (am_compose w ac cx ai)
  have ih := ag_distrib w (quat_j_twice w xt tk) qx qk (am_zero_right w rq)
  obtain ⟨J,eh⟩ := law.reversible.toProbeSum.total E H
  have ju := law.assoc ui ih eh (law.reversible.toProbeSum.zero law.origin U).2
  have fg := ad_right w law rs (am_compose w ad dt aj) (am_compose w bg gt bA) vt
  exact ⟨t,U,V,xt,ux,vt,raq_medial w (ag_distrib w ij ai aj ay)
    (an_swap w (ag_distrib w AB bA bB bc)) ((ag_rows w am_refl am_refl ju).mp eh) fg mn⟩

/-- The formula is forced by composition at one mark. -/
theorem quat_product_forced (w : rw_marked Q e o f M D P)
    (h : QuatAct Q e o f c d f x) (j : QuatAct Q e o f a b x y)
    (l : QuatAct Q e o f u v f y) : QuatMul Q e o a b c d u v := by
  have axes {A B Z Y : X} (t : QuatAct Q e o f A B Z Y) : Aligned Q e A ∧ Aligned Q e B := by
    obtain ⟨_,_,_,_,ax,bt,_⟩ := t
    exact ⟨ad_axis w ax,ad_axis w bt⟩
  obtain ⟨s,t,_,_,p⟩ := quat_mul_total w (axes j).1 (axes j).2 (axes h).1 (axes h).2
  obtain ⟨su,tv⟩ := quat_faithful w (quat_compose w p h j) l am_refl
  exact quat_mul_move w p su tv

theorem quat_mul_unique (w : rw_marked Q e o f M D P)
    (p : QuatMul Q e o a b c d u v) (q : QuatMul Q e o a b c d x y) :
    SameRow Q u x ∧ SameRow Q v y := by
  obtain ⟨ra,rb,rc,rd,_⟩ := quat_mul_axes w p
  obtain ⟨s,fs⟩ := quat_act_total w rc rd f
  obtain ⟨t,st⟩ := quat_act_total w ra rb s
  exact quat_faithful w (quat_compose w p fs st) (quat_compose w q fs st) am_refl

#print axioms QuatMul
#print axioms quat_mul_total
#print axioms quat_mul_move
#print axioms quat_mul_axes
#print axioms quat_compose
#print axioms quat_product_forced
#print axioms quat_mul_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
