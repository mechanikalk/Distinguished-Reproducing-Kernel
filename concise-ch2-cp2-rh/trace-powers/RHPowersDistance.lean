import RHPowersZero

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

variable {ι : X}

/-- For 2s−1=ι A and 2r−1=ι B the measured squared distance
    satisfies 4D=(B−A)². -/
theorem powers_distance (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e t) (turn : Turn Q e o ι)
    (rs : Aligned Q e s) (rr : Aligned Q e r)
    (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (rb : IntrinsicSum Q r b e) (bj : IntrinsicSum Q b j r)
    (ia : am_mul Q e o ι A d) (ib : am_mul Q e o ι B j)
    (ab : IntrinsicSum Q A δ B) (sd : am_star Q e o δ δ)
    (dd : am_mul Q e o δ δ l) :
    ∃ h H, RadialGram Q e o true s r h ∧ am_mul Q e o t h H ∧ am_mul Q e o t H l := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨x,sx⟩ := group.reversible.onto s r
  obtain ⟨q,xx⟩ := total x x
  have dq := gap_change w rb bj sa ad sx xx
  obtain ⟨_,id',_⟩ := am_total w (ad_axis w ia) δ
  have iq := am_move w id' am_refl am_refl (group.cancel (ag_distrib w ab ia id' ib) dq am_refl)
  obtain ⟨k,_,ik,_⟩ := am_star_total w (turn_axis w turn)
  have ni : NormAt Q e o ι e := ⟨k,ik,(turn_star w turn ik).2⟩
  obtain ⟨_,nq⟩ := scalar_norm w (am_closed w iq (ad_axis w dd))
  have eq := am_congr w (norm_mul w ni ⟨δ,sd,dd⟩ iq nq) am_one_left am_refl am_refl
  obtain ⟨v,qv,pq⟩ := nq
  have ql : NormAt Q e o q l := ⟨v,qv,am_move w pq am_refl am_refl eq⟩
  obtain ⟨h,nx⟩ := scalar_norm w (az_diff_axis w rs rr sx)
  have st := ap_star_add w am_star_one am_star_one ee ee
  have rt := am_star_axis w st
  obtain ⟨T,tt,_⟩ := am_total w rt t
  have f := norm_mul w ⟨t,st,tt⟩ nx ((ri_double w ee).mpr xx) ql
  obtain ⟨H,th,_⟩ := am_total w rt h
  obtain ⟨_,tH,_⟩ := am_total w rt H
  exact ⟨h,H,powers_reverse w rs rr sx nx,th,am_move w tH am_refl am_refl
    (am_rev (am_assoc w tt th f tH))⟩

/-- From k N(u−v)≤2 and 4D≤N(u−v), recover 2(kD)≤1.
    All comparisons are witnessed by sums with a nonnegative remainder. -/
theorem powers_shrink (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e t) (ck : rc_count Q e o k)
    (th : am_mul Q e o t h H) (tl : am_mul Q e o t H l)
    (pr : ro_real_square Q e o r) (lr : IntrinsicSum Q l r n)
    (kn : am_mul Q e o k n m) (pq : ro_real_square Q e o q) (mq : IntrinsicSum Q m q t) :
    ∃ u v y, am_mul Q e o k h u ∧ IntrinsicSum Q u u v ∧
      ro_real_square Q e o y ∧ IntrinsicSum Q v y e := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have pk := roc_nonnegative w ck
  have rk := ad_axis w kn
  obtain ⟨u,kh,_⟩ := am_total w rk h
  obtain ⟨v,kH,_⟩ := am_total w rk H
  obtain ⟨p,kl,_⟩ := am_total w rk l
  obtain ⟨j,kr,_⟩ := am_total w rk r
  have uu := ag_distrib w ((ri_double w ee).mp th) kh kh kH
  have vv := ag_distrib w ((ri_double w ee).mp tl) kH kH kl
  obtain ⟨s,jq⟩ := total j q
  have ps := ro_add w (ro_product w pk pr kr) pq jq
  have ps' := az_rotate w (ag_distrib w lr kl kr kn) jq mq
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) ee
  have rt := ad_axis w th
  obtain ⟨y,yt⟩ := ap_divide w rt (am_star_axis w (ro_self w ps)) pt.2
  have yy := (ri_double w ee).mp (aq_comm w yt rt)
  obtain ⟨_,vy⟩ := total v y
  have vy' := raq_medial w vv yy vy vy ps'
  exact ⟨u,v,y,kh,uu,ro_quot w pt.1 ps pt.2 yt,
    (ag_rows w am_refl am_refl (ri_half_unique w vy' ee am_refl)).mp vy⟩

#print axioms powers_distance
#print axioms powers_shrink
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
