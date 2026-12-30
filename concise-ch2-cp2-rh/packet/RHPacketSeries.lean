import RHRowPacket
import RHBandSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {I : X → Prop} {H : (X → X → Prop) → X → Prop}

/-- Coefficient of a formal Cauchy product. The segment enumerates
    the first exponent. The second exponent is determined by their sum. -/
def PacketConvolution (Q : X → X → Prop) (e o : X)
    (H : (X → X → Prop) → X → Prop) (A B : X → X → Prop) (n z : X) :=
  H (fun i a => ∃ j x y, IntrinsicSum Q i j n ∧ A i x ∧ B j y ∧ am_mul Q e o x y a) z

/-- The coefficient of the frame series at n for ratio d. -/
def PacketFrame (Q : X → X → Prop) (e o d n z : X) :=
  ∃ p k, rpow_at Q e o d n p ∧ IntrinsicSum Q n e k ∧ am_mul Q e o p k z

/-- A triangular count t is specified by twice its value, avoiding
    division. The two factors are the next two consecutive counts. -/
def PacketTriangle (Q : X → X → Prop) (e o n t : X) :=
  ∃ k r u, IntrinsicSum Q n e k ∧ IntrinsicSum Q k e r ∧
    IntrinsicSum Q t t u ∧ am_mul Q e o k r u

/-- The coefficient of the three-line series at n for ratio d. -/
def PacketTriple (Q : X → X → Prop) (e o d n z : X) :=
  ∃ p t, rpow_at Q e o d n p ∧ PacketTriangle Q e o n t ∧ am_mul Q e o p t z

theorem packet_triangle_unique (w : rw_marked Q e o f M D P)
    (s : PacketTriangle Q e o n a) (t : PacketTriangle Q e o n b) : SameRow Q a b := by
  obtain ⟨k,r,_,nk,kr,aa,prod⟩ := s
  obtain ⟨l,v,_,nl,lv,bb,prod'⟩ := t
  have kl := (an_group w).single nk nl
  have rv := (an_group w).single ((ag_rows w kl am_refl am_refl).mp kr) lv
  exact ri_half_unique w aa bb (am_congr w prod prod' kl rv)

/-- Each split i+j=n contributes the same power d^n. The interval
    sum of the two-line kernel therefore counts all degree-n monomials. -/
theorem packet_frame_product (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (seg : BandSegment Q e o n k I H) (nk : IntrinsicSum Q n e k)
    (pow : rpow_at Q e o d n p) (z : X) :
    PacketConvolution Q e o H (rpow_at Q e o d) (rpow_at Q e o d) n z ↔
      PacketFrame Q e o d n z := by
  constructor
  · intro sum
    obtain ⟨a,pa,_⟩ := am_total w (rpow_axis w pow) k
    have left : H (fun _ x => rpow_at Q e o d n x) z := by
      refine index_map seg.1 sum ?_
      rintro i v _ ⟨j,x,y,ij,ix,jy,xy⟩
      exact rpow_add w ix jy ij xy
    have right : H (fun _ x => rpow_at Q e o d n x) a := by
      refine index_map seg.1 (band_constant w pin seg pa) ?_
      intro i x _ eq
      subst x
      exact pow
    have za : SameRow Q z a := by
      refine index_single w seg.1 ?_ left right
      exact fun _ _ _ _ h g => rpow_unique w h g
    exact ⟨p,k,pow,nk,am_move w pa am_refl am_refl (am_rev za)⟩
  rintro ⟨q,l,dq,nl,ql⟩
  have pk := am_move w ql (rpow_unique w dq pow) ((an_group w).single nl nk) am_refl
  refine index_map seg.1 (band_constant w pin seg pk) ?_
  intro i v hi eq
  subst v
  obtain ⟨ci,j,cj,ij⟩ := (seg.2.1 i).mp hi
  obtain ⟨x,_,ix,_⟩ := rpow_total w pow.1 ci
  obtain ⟨y,_,jy,_⟩ := rpow_total w pow.1 cj
  exact ⟨j,x,y,ij,ix,jy,(rpow_add_iff w ix jy ij).mp pow⟩

/-- Multiplication by one further line weights each split by i+1. -/
theorem packet_weighted_product (w : rw_marked Q e o f M D P)
    (seg : BandSegment Q e o n k I H) (pow : rpow_at Q e o d n p) (z : X) :
    PacketConvolution Q e o H (PacketFrame Q e o d) (rpow_at Q e o d) n z ↔
      H (fun i a => ∃ v, IntrinsicSum Q i e v ∧ am_mul Q e o p v a) z := by
  constructor
  · intro sum
    refine index_map seg.1 sum ?_
    rintro i a _ ⟨j,x,y,ij,⟨u,v,iu,iv,uv⟩,jy,xy⟩
    have ry := rpow_axis w jy
    have yu := aq_comm w ((rpow_add_iff w iu jy ij).mp pow) ry
    exact ⟨v,iv,am_compose w yu uv (aq_comm w xy ry)⟩
  intro sum
  refine index_map seg.1 sum ?_
  rintro i a hi ⟨v,iv,pv⟩
  obtain ⟨ci,j,cj,ij⟩ := (seg.2.1 i).mp hi
  obtain ⟨u,ru,iu,_⟩ := rpow_total w pow.1 ci
  obtain ⟨y,ry,jy,_⟩ := rpow_total w pow.1 cj
  obtain ⟨x,uv,_⟩ := am_total w ru v
  obtain ⟨b,yx,_⟩ := am_total w ry x
  have yu := aq_comm w ((rpow_add_iff w iu jy ij).mp pow) ry
  have ba := am_congr w (am_compose w yu uv yx) pv am_refl am_refl
  have rx := am_closed w uv (am_star_axis w (rc_self w (rc_succ ci iv)))
  exact ⟨j,x,y,ij,⟨u,v,iu,iv,uv⟩,jy,aq_comm w (am_move w yx am_refl am_refl ba) rx⟩

/-- The third factor adds one line to the frame. The same enumeration
    computes the unsigned triangular dimension and every signed product. -/
theorem packet_triple_product (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (seg : BandSegment Q e o n k I H) (nk : IntrinsicSum Q n e k)
    (tri : BandTriangle Q e o k H) (pow : rpow_at Q e o d n p) (z : X) :
    PacketConvolution Q e o H (PacketFrame Q e o d) (rpow_at Q e o d) n z ↔
      PacketTriple Q e o d n z := by
  apply (packet_weighted_product w seg pow z).trans
  obtain ⟨r,t,u,kr,_,sum,tt,prod⟩ := tri
  have ht : PacketTriangle Q e o n t := ⟨k,r,u,nk,kr,tt,prod⟩
  have scaled {a : X} (pa : am_mul Q e o p t a) :
      H (fun i b => ∃ v, IntrinsicSum Q i e v ∧ am_mul Q e o p v b) a :=
    index_mul w pin seg.1 sum pa (fun _ v _ _ iv pv => ⟨v,iv,pv⟩)
  constructor
  · intro h
    obtain ⟨a,pa,_⟩ := am_total w (rpow_axis w pow) t
    have za : SameRow Q z a := by
      refine index_single w seg.1 ?_ h (scaled pa)
      rintro _ _ _ _ ⟨_,iv,pv⟩ ⟨_,ij,pj⟩
      exact am_congr w pv pj am_refl ((an_group w).single iv ij)
    exact ⟨p,t,pow,ht,am_move w pa am_refl am_refl (am_rev za)⟩
  rintro ⟨q,b,dq,hb,qb⟩
  exact scaled (am_move w qb (rpow_unique w dq pow) (packet_triangle_unique w hb ht) am_refl)

#print axioms PacketConvolution
#print axioms PacketFrame
#print axioms PacketTriangle
#print axioms PacketTriple
#print axioms packet_triangle_unique
#print axioms packet_frame_product
#print axioms packet_weighted_product
#print axioms packet_triple_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
