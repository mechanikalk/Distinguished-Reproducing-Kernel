import RHSingleClosure


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- Use the real coordinates determined by any quarter turn i.
    The images of (1,i) under multiplication by a unit z are
    (x,y), (-y,x). Under multiplication after conjugation they
    are (x,y), (y,-x). Compute both signed minors from the graph. -/
theorem single_phase (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (neg : IntrinsicSum Q e n o) (hz : NormAt Q e o z e) :
    ∃ x y c d h r u a b j, am_star Q e o x x ∧ am_star Q e o y y ∧
      IntrinsicSum Q x c o ∧ IntrinsicSum Q y d o ∧ am_star Q e o c c ∧ am_star Q e o d d ∧
      am_mul Q e o i y h ∧ IntrinsicSum Q x h z ∧ am_star Q e o i j ∧
      am_mul Q e o i x r ∧ am_mul Q e o i c u ∧
      am_mul Q e o z i a ∧ IntrinsicSum Q d r a ∧
      am_mul Q e o z j b ∧ IntrinsicSum Q y u b ∧
      hp_minor Q e o x y d x e ∧ hp_minor Q e o x y y c n := by
  have ri := turn_axis w hi
  have rz : Aligned Q e z := hz.elim (fun _ h => am_star_axis w h.1)
  obtain ⟨x,y,h,sx,sy,iy,xh⟩ := polar_angular_split w hi rz
  have rx := am_star_axis w sx
  have ry := am_star_axis w sy
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨c,xc,_⟩ := g.inverse x
  obtain ⟨d,yd,_⟩ := g.inverse y
  have sc := real_negative w (az_diff_axis w rx (am_null w) xc) (an_swap w xc) sx
  have sd := real_negative w (az_diff_axis w ry (am_null w) yd) (an_swap w yd) sy
  obtain ⟨j,rj,ij,_⟩ := am_star_total w ri
  obtain ⟨opp,inv⟩ := turn_star w hi ij
  obtain ⟨v,jy,_⟩ := am_total w rj y
  obtain ⟨t,xv⟩ := add x v
  obtain ⟨p,xx,_⟩ := am_total w rx x
  obtain ⟨q,yy,_⟩ := am_total w ry y
  obtain ⟨s,pq⟩ := add p q
  have se := norm_unique w ⟨t,ro_norm_sum w sx sy xx yy pq ij opp inv iy jy xh xv⟩ hz
  have sum := (ag_rows w am_refl am_refl se).mp pq
  obtain ⟨r,ix,_⟩ := am_total w ri x
  obtain ⟨u,ic,_⟩ := am_total w ri c
  obtain ⟨a,iz,_⟩ := am_total w ri z
  obtain ⟨b,jz,_⟩ := am_total w rj z
  obtain ⟨_,ih,_⟩ := am_total w ri h
  obtain ⟨_,jh,_⟩ := am_total w rj h
  obtain ⟨_,jx,_⟩ := am_total w rj x
  obtain ⟨m,em,ii⟩ := hi
  have id' := am_move w ih am_refl am_refl
    (am_rev (am_assoc w ii iy (sign_mul w em yd) ih))
  have jy' := am_move w jh am_refl am_refl
    (am_rev (am_assoc w (aq_comm w inv rj) iy am_one_left jh))
  have ju := am_move w jx am_refl am_refl (an_unique w
    (ad_right w g opp ix jx am_zero_left) (ag_distrib w xc ix ic (am_zero_right w ri)))
  obtain ⟨k,xk,_⟩ := am_total w rx c
  obtain ⟨l,yl,_⟩ := am_total w ry d
  have pk := ag_distrib w xc xx xk (am_zero_right w rx)
  have ql := ag_distrib w yd yy yl (am_zero_right w ry)
  exact ⟨x,y,c,d,h,r,u,a,b,j,sx,sy,xc,yd,sc,sd,iy,xh,ij,ix,ic,
    aq_comm w iz rz,an_swap w (ag_distrib w xh ix id' iz),
    aq_comm w jz rz,an_swap w (ag_distrib w xh ju jy' jz),
    ⟨p,l,xx,yl,an_swap w (ro_back w sum ql)⟩,
    ⟨k,q,xk,yy,ro_back w (an_swap w (ro_back w (an_swap w sum) pk)) neg⟩⟩

#print axioms single_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
