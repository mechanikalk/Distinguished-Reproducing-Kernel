import OPNameRepeat
import RHResidualCover
import RHDiamond
import RHTripleReading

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

/-- Use the two diagonals at reciprocal marks and the same mixed pair
    to build an actual step. The input coordinates can be arbitrary. -/
theorem op_step_exists (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rz : Aligned Q e z) (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (hp : PrimeEquation Q e o i p) (pq : am_mul Q e o p q b) (u h : X) :
    ∃ y j, PacketStep Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      z q u h b y j := by
  have cov := (residual_prime_iff w hi (fun _ => Iff.rfl) hq nq).mpr ⟨p,hp,pq⟩
  have nb := aq_live w pq hp.2.1 nq
  obtain ⟨x,_,_,_,qx,_⟩ := am_inverse w (gaussian_axis w hq) nq
  obtain ⟨y,_,_,_,by',_⟩ := am_inverse w (am_closed w pq (gaussian_axis w hq)) nb
  obtain ⟨r,_,_,_,pr,_⟩ := am_inverse w (ad_axis w pq) hp.2.1
  obtain ⟨t,rt,pt,_⟩ := am_star_total w (ad_axis w pq)
  obtain ⟨c,cc,_⟩ := (ac_total w x x).1
  obtain ⟨d,dd,_⟩ := (ac_total w y y).1
  obtain ⟨⟨k,kk,_⟩,l,ll,_⟩ := ac_total w x y
  obtain ⟨A,xx,_⟩ := ap_total w x x
  obtain ⟨B,yy,_⟩ := ap_total w y y
  obtain ⟨C,xy,_⟩ := ap_total w x y
  obtain ⟨a,zu,_⟩ := am_total w rz u
  obtain ⟨g,ha⟩ := (an_group w).reversible.toProbeSum.total h a
  obtain ⟨j,rg,_⟩ := am_total w (ad_axis w (am_reverse w pr)) g
  obtain ⟨v,tu,_⟩ := am_total w rt u
  obtain ⟨s,vj⟩ := (an_group w).reversible.toProbeSum.total v j
  exact ⟨s,j,t,r,a,g,v,⟨hq,cov,x,y,c,d,k,l,qx,by',cc,dd,kk,ll,
    ⟨x,x,y,A,C,cc,kk,ll,xx,xy,mixed_ratio w qx by' pq pt xx xy⟩,
    ⟨y,x,y,B,C,dd,kk,ll,yy,xy,mixed_inverse w qx by' pq pr yy xy⟩⟩,zu,ha,rg,tu,vj⟩

/-- In any realization the mixed reading has an inverse. Cancel that
    reading before transporting the two multipliers along equal rows. -/
theorem op_step_ratios (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pq : am_mul Q e o p q b)
    (edge : CellStep Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) q b t r) :
    am_star Q e o p t ∧ am_mul Q e o p r e := by
  obtain ⟨hq,_,x,y,c,d,k,l,qx,by',cx,dy,kx,lx,ht,hr⟩ := edge
  have hb := gaussian_mul w hi hp.1 hq pq
  obtain ⟨A,xx,_⟩ := ap_total w x x
  obtain ⟨B,yy,_⟩ := ap_total w y y
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨v,_,bv,_⟩ := am_star_total w (ad_axis w by')
  obtain ⟨s,qv,_⟩ := am_total w (ad_axis w qx) v
  have sa := inverse_mixed w qx by' bv qv xy
  have na := fun h => am_one_live w ((am_zero w sa).mpr (.inr h))
  have at' := residual_ratio w hi (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    hq hb qx by' cx kx lx xx xy ht
  have ar := residual_ratio w hi (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    hq hb qx by' dy kx lx yy xy hr
  obtain ⟨u,_,pu,_⟩ := am_star_total w (ad_axis w pq)
  obtain ⟨g,_,_,_,pg,_⟩ := am_inverse w (ad_axis w pq) hp.2.1
  have ut := (am_cancel w na (mixed_ratio w qx by' pq pu xx xy) at').mpr am_refl
  have gr := (am_cancel w na (mixed_inverse w qx by' pq pg yy xy) ar).mpr am_refl
  exact ⟨am_star_move w pu am_refl ut,am_move w pg am_refl gr am_refl⟩

theorem op_step_scale (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    {U H : X} (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pq : am_mul Q e o p q b) (qu : am_mul Q e o q u U) (qh : am_mul Q e o q h H)
    (step : PacketStep Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      z q u h b y j) :
    ∃ Y J, am_mul Q e o b y Y ∧ am_mul Q e o b j J ∧ NormStep Q e o z n U H Y J := by
  obtain ⟨t,r,a,d,v,edge,zu,ha,rd,tu,vj⟩ := step
  obtain ⟨pt,pr⟩ := op_step_ratios w hi hp pq edge
  exact packet_scale w (ad_axis w qu) pq pt pr pn qu qh zu ha rd tu vj

#print axioms op_step_exists
#print axioms op_step_ratios
#print axioms op_step_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
