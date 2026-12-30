import RHPacketTraceColumn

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

variable {F G H : X × X × X}

/-- Column convention. Sum the diagonal of the original matrix,
    form all three columns of its square, then contract those columns
    with the corresponding original rows to read the cube diagonal. -/
def PacketTraces (Q : X → X → Prop) (e o : X) (F G H : X × X × X) (d p q : X) :=
  PacketSum Q F.1 G.2.1 H.2.2 d ∧
    ∃ U V W i j k, hp_mulVec Q e o F G H F U ∧ hp_mulVec Q e o F G H G V ∧
      hp_mulVec Q e o F G H H W ∧ PacketSum Q U.1 V.2.1 W.2.2 p ∧
      hp_dot Q e o U (F.1,G.1,H.1) i ∧ hp_dot Q e o V (F.2.1,G.2.1,H.2.1) j ∧
      hp_dot Q e o W (F.2.2,G.2.2,H.2.2) k ∧ PacketSum Q i j k q

/-- S is the sum of the three pair products and k is the sum of
    both oriented cycles. The three power traces are 3, 3 + 2S
    and 3 + 6S + 3k in the recovered addition. -/
def PacketReadouts (Q : X → X → Prop) (e o : X) (F G H : X × X × X) (a b c r s : X) :=
  ∃ S k twice six triple d p q, PacketSum Q a b c S ∧ IntrinsicSum Q r s k ∧
    IntrinsicSum Q S S twice ∧ PacketSum Q twice twice twice six ∧
    PacketSum Q k k k triple ∧ PacketTraces Q e o F G H d p q ∧
    PacketSum Q e e e d ∧ IntrinsicSum Q d twice p ∧ PacketSum Q d six triple q

/-- The square and cube calculations use no Hermitian hypothesis
    and no assumptions on ranks or nonzero entries. -/
theorem packet_trace_matrix (w : rw_marked Q e o f M D P)
    (xy : am_mul Q e o x y a) (zt : am_mul Q e o z t b) (vu : am_mul Q e o v u c)
    (xz : am_mul Q e o x z i) (iv : am_mul Q e o i v r)
    (ut : am_mul Q e o u t j) (jy : am_mul Q e o j y s)
    (ry : Aligned Q e y) (rt : Aligned Q e t) :
    PacketReadouts Q e o (e,x,u) (y,e,z) (v,t,e) a b c r s := by
  have rx := ad_axis w xy
  have rz := ad_axis w zt
  have rv := ad_axis w vu
  have ru := ad_axis w ut
  obtain ⟨_,zv,zvx⟩ := packet_trace_cycle w xz iv rz rv
  obtain ⟨_,vx,vxz⟩ := packet_trace_cycle w zv zvx rv rx
  obtain ⟨_,ty,tyu⟩ := packet_trace_cycle w ut jy rt ry
  obtain ⟨_,yu,yut⟩ := packet_trace_cycle w ty tyu ry ru
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨a₁,ac⟩ := add a c
  obtain ⟨a₂,ba⟩ := add b a
  obtain ⟨a₃,cb⟩ := add c b
  obtain ⟨k,rs⟩ := add r s
  obtain ⟨p₁,q₁,m₁,n₁,h₁,l₁,F',d₁,ep₁,bk₁,bh₁,pl₁⟩ :=
    packet_trace_column w xy (aq_comm w vu ru) xz iv ut jy ry rv rz rt ac rs
  obtain ⟨p₂,q₂,m₂,n₂,h₂,l₂,G',d₂,ep₂,bk₂,bh₂,pl₂⟩ :=
    packet_trace_column w zt (aq_comm w xy ry) zv zvx yu yut rt rx rv ru ba rs
  obtain ⟨p₃,q₃,m₃,n₃,h₃,l₃,H',d₃,ep₃,bk₃,bh₃,pl₃⟩ :=
    packet_trace_column w vu (aq_comm w zt rt) vx vxz ty tyu ru rz rx ry cb rs
  obtain ⟨S,as'⟩ := add a a₃
  have pairs : PacketSum Q a b c S := ⟨a₃,an_swap w cb,as'⟩
  obtain ⟨twice,ss⟩ := add S S
  have both := packet_trace_add w pairs (packet_trace_rotate w pairs) ac ba cb ss
  obtain ⟨two,ee⟩ := add e e
  obtain ⟨d,ed⟩ := add e two
  have first : PacketSum Q e e e d := ⟨two,ee,ed⟩
  obtain ⟨p,dp⟩ := add d twice
  have second := packet_trace_add w first both ep₁ ep₂ ep₃ dp
  obtain ⟨kk',kk⟩ := add k k
  obtain ⟨triple,kt⟩ := add k kk'
  have cycles : PacketSum Q k k k triple := ⟨kk',kk,kt⟩
  obtain ⟨h,th⟩ := add twice triple
  obtain ⟨l,tl⟩ := add twice h
  obtain ⟨q,pq⟩ := add p l
  have inner := packet_trace_add w both cycles bk₁ bk₂ bk₃ th
  have outer := packet_trace_add w both inner bh₁ bh₂ bh₃ tl
  have third := packet_trace_add w second outer pl₁ pl₂ pl₃ pq
  obtain ⟨four,tt⟩ := add twice twice
  obtain ⟨six,tf⟩ := add twice four
  obtain ⟨all,ta⟩ := add twice l
  have sa := defect_assoc w tf (defect_assoc w tt th tl) ta
  refine ⟨S,k,twice,six,triple,d,p,q,pairs,rs,ss,⟨four,tt,tf⟩,cycles,?_,
    first,dp,all,sa,az_rotate w dp ta pq⟩
  refine ⟨first,(p₁,q₁,m₁),(m₂,p₂,q₂),(q₃,m₃,p₃),n₁,n₂,n₃,F',?_,?_,second,d₁,
    packet_trace_dot w d₂,packet_trace_dot w (packet_trace_dot w d₃),third⟩
  · exact ⟨packet_trace_dot w G'.2.2,packet_trace_dot w G'.1,packet_trace_dot w G'.2.1⟩
  exact ⟨packet_trace_dot w (packet_trace_dot w H'.2.1),
    packet_trace_dot w (packet_trace_dot w H'.2.2),packet_trace_dot w (packet_trace_dot w H'.1)⟩

#print axioms PacketTraces
#print axioms PacketReadouts
#print axioms packet_trace_matrix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
