import RHPacketTraceMatrix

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

variable {sign : Bool} {A B C : X × X}

/-- One matrix supplies the determinant, characteristic cubic and
    three power traces. Its six entries are readings of the given
    relation E. The scalar r is the forward cycle and s its adjoint. -/
def PacketTraceTriangle (Q : X → X → Prop) (e o : X)
    (E : (X × X) → (X × X) → X → Prop) (A B C : X × X) (a b c r d : X) :=
  ∃ x u y z v t s, E A B x ∧ E A C u ∧ E B A y ∧ E B C z ∧ E C A v ∧ E C B t ∧
    am_star Q e o r s ∧ hp_det Q e o (e,x,u) (y,e,z) (v,t,e) d ∧
    PacketReadouts Q e o (e,x,u) (y,e,z) (v,t,e) a b c r s ∧
    ∀ h k, Aligned Q e h → (CenteredDet Q e o x u y z v t h k ↔ RankCubic Q e o a b c r s h k)

/-- Outgoing normalization works for either sign, including mixed
    diagonal signs. No nonvanishing of a mixed entry is needed. -/
theorem packet_trace_gram (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (tri : GramTriangle Q e o sign A B C a b c r d) :
    PacketTraceTriangle Q e o (OutgoingRatio Q e o (hs_form Q e o sign)) A B C a b c r d := by
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,det⟩ := tri.2.2.2.2
  have xy := gram_pair_product w ab ba tri.1
  have zt := gram_pair_product w bc cb tri.2.1
  have vu := gram_pair_product w ca ac tri.2.2.1
  have ry := gram_entry_axis w ba
  have rt := gram_entry_axis w cb
  obtain ⟨i,xz,_⟩ := am_total w (gram_entry_axis w ab) z
  obtain ⟨r',iv,_⟩ := am_total w (am_closed w xz (gram_entry_axis w bc)) v
  have eq := gram_loop_single w (x:=r') ⟨x,z,v,i,ab,bc,ca,xz,iv⟩ tri.2.2.2.1
  obtain ⟨j,ut,_⟩ := am_total w (gram_entry_axis w ac) t
  obtain ⟨s,jy,_⟩ := am_total w (am_closed w ut rt) y
  have rev : GramLoop Q e o sign A C B s := ⟨u,t,y,j,ac,cb,ba,ut,jy⟩
  have rs := gram_loop_adjoint w tri.2.2.2.1 rev
  refine ⟨x,u,y,z,v,t,s,ab,ac,ba,bc,ca,cb,rs,det,
    packet_trace_matrix w xy zt vu xz (am_move w iv am_refl am_refl eq) ut jy ry rt,?_⟩
  intro h k rh
  exact (gram_characteristic_at w pin ab ac ba bc ca cb).symm.trans (gram_characteristic w tri rs rh)

/-- For unit representatives the actual homogeneous entries form
    the matrix, with the same six readings as outgoing normalization. -/
theorem packet_trace_unit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (tri : GramTriangle Q e o sign A B C a b c r d)
    (aa : hs_form Q e o sign A A e) (bb : hs_form Q e o sign B B e)
    (cc : hs_form Q e o sign C C e) :
    PacketTraceTriangle Q e o (hs_form Q e o sign) A B C a b c r d := by
  have raw {U V : X × X} {p : X} (unit : hs_form Q e o sign U U e)
      (edge : OutgoingRatio Q e o (hs_form Q e o sign) U V p) : hs_form Q e o sign U V p := by
    obtain ⟨_,t,uu,uv,_,pj⟩ := edge
    have pe := am_move w pj am_refl (hs_unique w uu unit) am_refl
    have eq : p = t := pin (rw_exact pin (hs_axis w uv))
      (am_congr w (am_one_right w (ad_axis w pe)) pe am_refl am_refl)
    cases eq
    exact uv
  obtain ⟨x,u,y,z,v,t,s,ab,ac,ba,bc,ca,cb,data⟩ := packet_trace_gram w pin tri
  exact ⟨x,u,y,z,v,t,s,raw aa ab,raw aa ac,raw bb ba,raw bb bc,raw cc ca,raw cc cb,data⟩

/-- Positive diagonals supply all three unit representatives together.
    Both trace computations use the same pair and cycle invariants. -/
theorem packet_trace_signed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (tri : GramTriangle Q e o sign A B C a b c r d)
    (pa : ∃ d, hs_form Q e o sign A A d ∧ ro_positive Q e o d)
    (pb : ∃ d, hs_form Q e o sign B B d ∧ ro_positive Q e o d)
    (pc : ∃ d, hs_form Q e o sign C C d ∧ ro_positive Q e o d) :
    ∃ i j k U V W, hs_smul Q e o i U A ∧ hs_smul Q e o j V B ∧ hs_smul Q e o k W C ∧
      ¬ SameRow Q i o ∧ ¬ SameRow Q j o ∧ ¬ SameRow Q k o ∧
      hs_form Q e o sign U U e ∧ hs_form Q e o sign V V e ∧ hs_form Q e o sign W W e ∧
      PacketTraceTriangle Q e o (hs_form Q e o sign) U V W a b c r d ∧
      PacketTraceTriangle Q e o (Amplitude Q e o (hs_form Q e o sign)) A B C a b c r d := by
  obtain ⟨i,j,k,U,V,W,ia,jb,kc,ni,nj,nk,uu,vv,ww,f₁,f₂,f₃,f₄,f₅,f₆⟩ := gram_unit_matrix w pin pa pb pc
  have other := (gram_triangle_gauge w pin ia jb kc ni nj nk).mpr tri
  obtain ⟨x,u,y,z,v,t,s,uv,uw,vu,vw,wu,wv,data⟩ := packet_trace_gram w pin other
  exact ⟨i,j,k,U,V,W,ia,jb,kc,ni,nj,nk,uu,vv,ww,packet_trace_unit w pin other uu vv ww,
    x,u,y,z,v,t,s,(f₁ x).mp uv,(f₂ u).mp uw,(f₃ y).mp vu,(f₄ z).mp vw,(f₅ v).mp wu,(f₆ t).mp wv,data⟩

#print axioms PacketTraceTriangle
#print axioms packet_trace_gram
#print axioms packet_trace_unit
#print axioms packet_trace_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
