import RHSixPeriod
import RHGramVolume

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {A B C F G H : X × X × X}

theorem rank_scale_last (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A B C d) (scale : hp_smul Q e o a C F)
    (mul : am_mul Q e o a d r) : hp_det Q e o A B F r := by
  obtain ⟨ha,hb,hc,T,ab,ct⟩ := vol
  exact ⟨ha,hb,⟨am_closed w scale.1 hc.1,am_closed w scale.2.1 hc.2.1,
    am_closed w scale.2.2 hc.2.2⟩,T,ab,hp_dot_scale w ct scale mul⟩

theorem rank_scale_three (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A B C e) (af : hp_smul Q e o a A F)
    (bg : hp_smul Q e o a B G) (ch : hp_smul Q e o a C H)
    (cube : hs_cube Q e o a r) : hp_det Q e o F G H r := by
  obtain ⟨_,aa,ar⟩ := cube
  have v := rank_scale_last w vol ch (am_one_right w (ad_axis w aa))
  have v' := rank_scale_last w (hp_rotate_det w v) af aa
  exact hp_rotate_det w (rank_scale_last w (hp_rotate_det w v') bg ar)

/-- Insert the reciprocal determinant on the first line. The input
    columns of the frame need not be unitary. -/
theorem rank_embed (w : rw_marked Q e o f M D P)
    (rr : Aligned Q e r) (rs : Aligned Q e s)
    (frame : hp_minor Q e o p q r s d) (nd : ¬ SameRow Q d o) :
    ∃ h, am_mul Q e o h d e ∧ hp_det Q e o (h,o,o) (o,p,q) (o,r,s) e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨h,rh,_,_,_,hd,_⟩ := am_inverse w (hp_minor_axis w rr rs frame) nd
  have ⟨_,_,pu,qu,_⟩ := frame
  have rp := ad_axis w pu
  have rq := ad_axis w qu
  have ro := am_null w
  refine ⟨h,hd,hp_rotate_det w (hp_rotate_det w ?_)⟩
  exact ⟨⟨ro,rp,rq⟩,⟨ro,rr,rs⟩,⟨rh,ro,ro⟩,(d,o,o),
    ⟨frame,⟨o,o,am_zero_right w rq,am_zero_left,(zero o).1⟩,
      ⟨o,o,am_zero_left,am_zero_right w rp,(zero o).1⟩⟩,
    e,o,o,o,hd,am_zero_left,am_zero_left,(zero o).1,(zero e).2⟩

/-- Independently scale a determinant-one carrier by z² and a
    determinant-one frame by z³. Read the two resulting determinants. -/
def RankRead (Q : X → X → Prop) (e o z : X) (A B C : X × X × X) (p q r s x y : X) :=
  ∃ a b F G H i j k l, am_mul Q e o z z a ∧ hs_cube Q e o z b ∧
    hp_smul Q e o a A F ∧ hp_smul Q e o a B G ∧ hp_smul Q e o a C H ∧
    am_mul Q e o b p i ∧ am_mul Q e o b q j ∧ am_mul Q e o b r k ∧ am_mul Q e o b s l ∧
    hp_det Q e o F G H x ∧ hp_minor Q e o i j k l y

theorem rank_read_total (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (vol : hp_det Q e o A B C e) (frame : hp_minor Q e o p q r s e) :
    ∃ x, RankRead Q e o z A B C p q r s x x := by
  obtain ⟨a,aa,_⟩ := am_total w rz z
  have ra := am_closed w aa rz
  obtain ⟨b,ab,_⟩ := am_total w rz a
  have rb := am_closed w ab ra
  obtain ⟨x,bb,_⟩ := am_total w rb b
  have cube : hs_cube Q e o z b := ⟨a,aa,ab⟩
  obtain ⟨F,af⟩ := hp_smul_total w ra A
  obtain ⟨G,bg⟩ := hp_smul_total w ra B
  obtain ⟨H,ch⟩ := hp_smul_total w ra C
  obtain ⟨i,pi,_⟩ := am_total w rb p
  obtain ⟨j,qj,_⟩ := am_total w rb q
  obtain ⟨k,rk,_⟩ := am_total w rb r
  obtain ⟨l,sl,_⟩ := am_total w rb s
  exact ⟨x,a,b,F,G,H,i,j,k,l,aa,cube,af,bg,ch,pi,qj,rk,sl,
    rank_scale_three w vol af bg ch (hs_cube_product w cube cube aa bb),
    hp_minor_scale w frame bb pi qj rk sl (am_one_right w (am_closed w bb rb))⟩

theorem rank_read_lock (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A B C e) (frame : hp_minor Q e o p q r s e)
    (read : RankRead Q e o z A B C p q r s x y) :
    SameRow Q x y ∧ (SameRow Q x e ↔ MuSix Q e o z) := by
  obtain ⟨a,b,F,G,H,i,j,k,l,aa,cube,af,bg,ch,pi,qj,rk,sl,hx,hy⟩ := read
  have rb := ad_axis w pi
  obtain ⟨t,bb,_⟩ := am_total w rb b
  have xt := hp_det_unique w hx (rank_scale_three w vol af bg ch (hs_cube_product w cube cube aa bb))
  have yt := hp_minor_unique w hy (hp_minor_scale w frame bb pi qj rk sl
    (am_one_right w (am_closed w bb rb)))
  refine ⟨am_trans xt (am_rev yt),fun xe =>
    ⟨b,cube,am_move w bb am_refl am_refl (am_trans (am_rev xt) xe)⟩,?_⟩
  rintro ⟨u,⟨v,zv,zu⟩,uu⟩
  obtain ⟨d,zd,zb⟩ := cube
  have bu := am_congr w zb zu am_refl (am_congr w zd zv am_refl am_refl)
  exact am_trans xt (am_congr w bb uu bu bu)

#print axioms rank_scale_last
#print axioms rank_scale_three
#print axioms rank_embed
#print axioms RankRead
#print axioms rank_read_total
#print axioms rank_read_lock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
