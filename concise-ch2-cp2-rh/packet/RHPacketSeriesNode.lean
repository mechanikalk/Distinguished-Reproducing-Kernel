import RHPacketSeriesResidual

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

/-- The same finite enumeration computes both Cauchy products. The
    square of the signed frame coefficient is the unsigned grid count. -/
def PacketSeriesAt (Q : X → X → Prop) (e o d n k t s : X)
    (H : (X → X → Prop) → X → Prop) :=
  let A := rpow_at Q e o d
  let B := PacketFrame Q e o d
  let C := PacketTriple Q e o d
  ∃ p x y, A n p ∧ am_mul Q e o p p e ∧ am_mul Q e o p k x ∧
    am_mul Q e o p t y ∧ am_mul Q e o x x s ∧
    ∀ z, (A n z ↔ z = p) ∧ (B n z ↔ z = x) ∧ (C n z ↔ z = y) ∧
      (PacketConvolution Q e o H A A n z ↔ B n z) ∧
      (PacketConvolution Q e o H B A n z ↔ C n z)

theorem packet_series_at (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (nk : IntrinsicSum Q n e k)
    (seg : BandSegment Q e o n k I H) (tri : BandTriangle Q e o k H)
    (ht : rc_count Q e o t) (triangle : PacketTriangle Q e o n t)
    (kk : am_mul Q e o k k s) (dd : am_mul Q e o d d e) :
    PacketSeriesAt Q e o d n k t s H := by
  unfold PacketSeriesAt
  intro A B C
  obtain ⟨p,rp,np,_⟩ := rpow_total w (ad_axis w dd) hn
  obtain ⟨x,pk,_⟩ := am_total w rp k
  obtain ⟨y,pt,_⟩ := am_total w rp t
  have pp := (rpow_product w dd np np).mp (rpow_unit w hn)
  have rx := am_closed w pk (ad_axis w kk)
  have ry := am_closed w pt (am_star_axis w (rc_self w ht))
  refine ⟨p,x,y,np,pp,pk,pt,aq_quad w pp kk pk pk am_one_left,?_⟩
  intro z
  refine ⟨⟨fun nz => pin (rw_exact pin rp) (rpow_unique w nz np),?_⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,packet_frame_product w pin seg nk np z,
    packet_triple_product w pin seg nk tri np z⟩
  · intro eq
    subst z
    exact np
  · rintro ⟨q,l,nq,nl,ql⟩
    exact pin (rw_exact pin rx)
      (am_congr w ql pk (rpow_unique w nq np) ((an_group w).single nl nk))
  · intro eq
    subst z
    exact ⟨p,k,np,nk,pk⟩
  · rintro ⟨q,v,nq,hv,qv⟩
    exact pin (rw_exact pin ry)
      (am_congr w qv pt (rpow_unique w nq np) (packet_triangle_unique w hv triangle))
  intro eq
  subst z
  exact ⟨p,t,np,triangle,pt⟩

/-- Degree-n monomials in two variables are indexed without repetition
    by the first exponent. The other exponent is forced as a count. -/
theorem packet_exponents (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (seg : BandSegment Q e o n k I H) (i : X) :
    I i ↔ rc_count Q e o i ∧ ∃ j, rc_count Q e o j ∧ IntrinsicSum Q i j n ∧
      ∀ v, IntrinsicSum Q i v n → v = j := by
  apply (seg.2.1 i).trans
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨j,hj,ij⟩
    exact ⟨j,hj,ij,fun _ iv => pin (rw_exact pin (am_star_axis w (rc_self w hj)))
      ((an_group w).cancel iv ij am_refl)⟩
  rintro ⟨j,hj,ij,_⟩
  exact ⟨j,hj,ij⟩

/-- The ratio d is -ε in the formal variable. The noncompact ratio
    is the unit and the compact ratio m is its additive opposite.
    The functions H count indices, pairs and the scalar band on the
    very same degree segment. No convergence condition is involved. -/
def PacketSeriesLaws (Q : X → X → Prop) (e o : X) :=
  ∃ m, IntrinsicSum Q e m o ∧
    PacketResidual Q e o e ∧ PacketResidual Q e o m ∧
    ∀ n, rc_count Q e o n →
      ∃ k I H t s u, IntrinsicSum Q n e k ∧ BandSegment Q e o n k I H ∧
        (∀ i, I i ↔ rc_count Q e o i ∧ ∃ j, rc_count Q e o j ∧ IntrinsicSum Q i j n ∧
          ∀ v, IntrinsicSum Q i v n → v = j) ∧
        rc_count Q e o t ∧ H (fun i a => IntrinsicSum Q i e a) t ∧
        PacketTriangle Q e o n t ∧
        am_mul Q e o k k s ∧ am_mul Q e o s k u ∧
        H (fun _ => H (fun _ a => a = e)) s ∧ H (fun i => H (BandDimension Q e o n i)) u ∧
        PacketSeriesAt Q e o e n k t s H ∧ PacketSeriesAt Q e o m n k t s H ∧
        (∀ z, PacketFrame Q e o e n z ↔ z = k) ∧
        (∀ z, PacketFrame Q e o m n z ↔ ∃ p, rpow_at Q e o m n p ∧ am_mul Q e o p k z)

theorem packet_series_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    PacketSeriesLaws Q e o := by
  obtain ⟨m,em,me⟩ := (an_group w).inverse e
  have mm := (an_left w em).mpr me
  refine ⟨m,em,packet_residual w am_unit,packet_residual w (ad_axis w mm),?_⟩
  intro n hn
  obtain ⟨k,I,H,nk,seg,tri,s,u,kk,sk,grid,band⟩ := band_sum_laws w pin n hn
  obtain ⟨r,t,v,kr,ht,sum,tt,prod⟩ := tri
  have ht' : PacketTriangle Q e o n t := ⟨k,r,v,nk,kr,tt,prod⟩
  have laws {d : X} (dd : am_mul Q e o d d e) :=
    packet_series_at w pin hn nk seg ⟨r,t,v,kr,ht,sum,tt,prod⟩ ht ht' kk dd
  refine ⟨k,I,H,t,s,u,nk,seg,packet_exponents w pin seg,ht,sum,ht',kk,sk,grid,band,
    laws (d:=e) am_one_left,laws mm,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨p,l,np,nl,pl⟩
      exact pin (rw_exact pin (ad_axis w kk))
        (am_congr w pl am_one_left (rpow_unique w np (rpow_unit w hn))
          ((an_group w).single nl nk))
    intro eq
    subst z
    exact ⟨e,k,rpow_unit w hn,nk,am_one_left⟩
  intro z
  constructor
  · rintro ⟨p,l,np,nl,pl⟩
    exact ⟨p,np,am_move w pl am_refl ((an_group w).single nl nk) am_refl⟩
  rintro ⟨p,np,pk⟩
  exact ⟨p,k,np,nk,pk⟩

/-- The contact datum supplies the count origin, normalized axis,
    both signs and all degrees of the recorded frame series. -/
theorem packet_series_node (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧
      hs_member K L (PacketSeriesLaws Q e o) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨e,o,K,L,s,ra_origin w,(hs_member_rule s _).mp (packet_series_laws w pin)⟩

#print axioms PacketSeriesAt
#print axioms packet_series_at
#print axioms packet_exponents
#print axioms PacketSeriesLaws
#print axioms packet_series_laws
#print axioms packet_series_node
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
