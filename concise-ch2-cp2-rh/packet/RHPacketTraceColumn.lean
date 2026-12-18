import RHRowPacket
import RHGramReturn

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

/-- Three recovered summands, grouped in the order of hp_dot. -/
def PacketSum (Q : X → X → Prop) (a b c d : X) :=
  ∃ j, IntrinsicSum Q b c j ∧ IntrinsicSum Q a j d

theorem packet_trace_rotate (w : rw_marked Q e o f M D P)
    (sum : PacketSum Q a b c d) : PacketSum Q c a b d := by
  obtain ⟨j,bc,aj⟩ := sum
  obtain ⟨i,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨i,ab,an_swap w (defect_assoc w ab bc aj)⟩

theorem packet_trace_add (w : rw_marked Q e o f M D P)
    (left : PacketSum Q a b c d) (right : PacketSum Q x y z t)
    (ax : IntrinsicSum Q a x i) (by' : IntrinsicSum Q b y j)
    (cz : IntrinsicSum Q c z k) (dt : IntrinsicSum Q d t l) : PacketSum Q i j k l := by
  obtain ⟨p,bc,ap⟩ := left
  obtain ⟨q,yz,xq⟩ := right
  obtain ⟨m,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨m,raq_medial w bc yz by' cz pq,raq_medial w ap xq ax pq dt⟩

theorem packet_trace_dot (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o (a,b,c) (x,y,z) d) : hp_dot Q e o (c,a,b) (z,x,y) d := by
  obtain ⟨i,j,k,l,ax,by',cz,jk,il⟩ := h
  obtain ⟨m,ij,km⟩ := packet_trace_rotate w (a:=i) (b:=j) (c:=k) (d:=d) ⟨l,jk,il⟩
  exact ⟨k,i,j,m,cz,ax,by',ij,km⟩

theorem packet_trace_cycle (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b i) (ic : am_mul Q e o i c r)
    (rb : Aligned Q e b) (rc : Aligned Q e c) :
    ∃ j, am_mul Q e o b c j ∧ am_mul Q e o j a r := by
  obtain ⟨j,bc,_⟩ := am_total w rb c
  obtain ⟨_,aj,_⟩ := am_total w (ad_axis w ab) j
  exact ⟨j,bc,aq_comm w (am_move w aj am_refl am_refl (am_rev (am_assoc w ab bc ic aj)))
    (am_closed w bc rc)⟩

/-- At the first vertex the square contributes 1 + b, where b is
    the sum of the two incident pair products. The cube contributes
    the square entry plus b + (b + k), with k the two oriented cycles.
    The off-diagonal entries of the square are computed as well. -/
theorem packet_trace_column (w : rw_marked Q e o f M D P)
    (xy : am_mul Q e o x y a) (uv : am_mul Q e o u v c)
    (xz : am_mul Q e o x z i) (iv : am_mul Q e o i v r)
    (ut : am_mul Q e o u t j) (jy : am_mul Q e o j y s)
    (ry : Aligned Q e y) (rv : Aligned Q e v) (rz : Aligned Q e z) (rt : Aligned Q e t)
    (ac : IntrinsicSum Q a c b) (rs : IntrinsicSum Q r s k) :
    ∃ p q m n h l, hp_mulVec Q e o (e,x,u) (y,e,z) (v,t,e) (e,x,u) (p,q,m) ∧
      hp_dot Q e o (p,q,m) (e,y,v) n ∧ IntrinsicSum Q e b p ∧
      IntrinsicSum Q b k h ∧ IntrinsicSum Q b h l ∧ IntrinsicSum Q p l n := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,eb⟩ := add e b
  obtain ⟨d,xj⟩ := add x j
  obtain ⟨q,xd⟩ := add x d
  obtain ⟨g,iu⟩ := add i u
  obtain ⟨m,ug⟩ := add u g
  have rx := ad_axis w xy
  have ru := ad_axis w uv
  have square : hp_mulVec Q e o (e,x,u) (y,e,z) (v,t,e) (e,x,u) (p,q,m) :=
    ⟨⟨e,a,c,b,am_one_left,xy,uv,ac,eb⟩,
     ⟨x,x,j,d,am_one_left,am_one_right w rx,ut,xj,xd⟩,
     ⟨u,i,u,g,am_one_left,xz,am_one_right w ru,iu,ug⟩⟩
  obtain ⟨yd',yd,_⟩ := am_total w ry d
  obtain ⟨yq',yq,_⟩ := am_total w ry q
  obtain ⟨vg',vg,_⟩ := am_total w rv g
  obtain ⟨vm',vm,_⟩ := am_total w rv m
  have yx := aq_comm w xy ry
  have vu := aq_comm w uv rv
  have as' := ag_distrib w xj yx (aq_comm w jy ry) yd
  have rc := ag_distrib w iu (aq_comm w iv rv) vu vg
  obtain ⟨h,bk⟩ := add b k
  obtain ⟨l,bh⟩ := add b h
  obtain ⟨n,pl⟩ := add p l
  have inner := raq_medial w ac (an_swap w rs) as' (an_swap w rc) bk
  have outer := raq_medial w ac inner (ag_distrib w xd yx yd yq) (ag_distrib w ug vu vg vm) bh
  obtain ⟨rp,rq,rm⟩ := hp_vec_axes w
    (show hp_axes Q e (e,x,u) from ⟨am_unit,rx,ru⟩)
    (show hp_axes Q e (y,e,z) from ⟨ry,am_unit,rz⟩)
    (show hp_axes Q e (v,t,e) from ⟨rv,rt,am_unit⟩) square
  exact ⟨p,q,m,n,h,l,square,⟨p,yq',vm',l,am_one_right w rp,aq_comm w yq rq,
    aq_comm w vm rm,outer,pl⟩,eb,bk,bh,pl⟩

#print axioms PacketSum
#print axioms packet_trace_rotate
#print axioms packet_trace_add
#print axioms packet_trace_dot
#print axioms packet_trace_cycle
#print axioms packet_trace_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
