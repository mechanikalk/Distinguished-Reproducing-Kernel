import RHReachBand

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


/-- Read the three principal minors and the full determinant
    of the centered three-point matrix. The negative of their
    second-order sum and the sum of the two orientations supply
    the two lower coefficients of the centered cubic. -/
theorem reach_minors (w : rw_marked Q e o f M D P) :
    ∀ (sign : Bool) (A B C : X × X) d, GramNormalized Q e o sign A B C d →
    ∃ x u y z v t a b c r s l m na nb nc j p k,
      OutgoingRatio Q e o (hs_form Q e o sign) A B x ∧
      OutgoingRatio Q e o (hs_form Q e o sign) A C u ∧
      OutgoingRatio Q e o (hs_form Q e o sign) B A y ∧
      OutgoingRatio Q e o (hs_form Q e o sign) B C z ∧
      OutgoingRatio Q e o (hs_form Q e o sign) C A v ∧
      OutgoingRatio Q e o (hs_form Q e o sign) C B t ∧
      GramTriangle Q e o sign A B C a b c r d ∧ am_star Q e o r s ∧
      hp_minor Q e o o x y o na ∧ hp_minor Q e o o z t o nb ∧ hp_minor Q e o o v u o nc ∧
      IntrinsicSum Q a b l ∧ IntrinsicSum Q c l m ∧
      IntrinsicSum Q na nb j ∧ IntrinsicSum Q nc j p ∧ IntrinsicSum Q m p o ∧
      hp_det Q e o (o,x,u) (y,o,z) (v,t,o) k ∧ IntrinsicSum Q r s k ∧
      ∀ h q, Aligned Q e h →
        (GramCharacteristic Q e o sign A B C h q ↔ RankCubic Q e o a b c r s h q) := by
  intro sign A B C d vol
  obtain ⟨a,b,c,r,tri⟩ := (gram_normalized_packet w).mp vol
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,_⟩ := vol
  have first := tri.1
  have second := tri.2.1
  have third := tri.2.2.1
  have loop := tri.2.2.2.1
  have xy := gram_pair_product w ab ba first
  have zt := gram_pair_product w bc cb second
  have vu := gram_pair_product w ca ac third
  obtain ⟨i,xz,_⟩ := am_total w (gram_entry_axis w ab) z
  obtain ⟨r',iv,_⟩ := am_total w (am_closed w xz (gram_entry_axis w bc)) v
  have eq := gram_loop_single w (x:=r') ⟨x,z,v,i,ab,bc,ca,xz,iv⟩ loop
  have ru := gram_entry_axis w ac
  have ry := gram_entry_axis w ba
  have rt := gram_entry_axis w cb
  obtain ⟨j,uy,_⟩ := am_total w ru y
  obtain ⟨s',jt,_⟩ := am_total w (am_closed w uy ry) t
  obtain ⟨l,ut,_⟩ := am_total w ru t
  obtain ⟨_,yk,_⟩ := am_total w ry l
  have sy := az_actions w (ap_star_add w) (aq_comm w uy ry) (aq_comm w jt rt) (aq_comm w ut rt) yk
  have ky := aq_comm w (am_move w yk am_refl am_refl (am_rev sy)) (am_closed w ut rt)
  have rev : GramLoop Q e o sign A C B s' := ⟨u,t,y,l,ac,cb,ba,ut,ky⟩
  have rs := gram_loop_adjoint w loop rev
  obtain ⟨k,det⟩ := hp_det_total w (F:=(o,x,u)) (G:=(y,o,z)) (H:=(v,t,o))
    ⟨am_null w,gram_entry_axis w ab,ru⟩ ⟨ry,am_null w,gram_entry_axis w bc⟩
    ⟨gram_entry_axis w ca,rt,am_null w⟩
  obtain ⟨g,m,n,h,_,l',p,add,all',sum,om,_,oo,hk,ln⟩ :=
    diagonal_cubic w det xy zt vu xz (am_move w iv am_refl am_refl eq) uy jt
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have kp := (an_group w).single (zero k).1
    ((ag_rows w (am_congr w om am_zero_left am_refl am_refl) am_refl am_refl).mp hk)
  have np := (an_group w).single (zero n).1
    ((ag_rows w (am_congr w oo am_zero_left am_refl am_refl) am_refl am_refl).mp ln)
  have nk := am_trans np (am_rev kp)
  obtain ⟨na,an'⟩ := (an_group w).reversible.onto a o
  obtain ⟨nb,bn⟩ := (an_group w).reversible.onto b o
  obtain ⟨nc,cn⟩ := (an_group w).reversible.onto c o
  obtain ⟨j',jj⟩ := (an_group w).reversible.toProbeSum.total na nb
  obtain ⟨p',pp⟩ := (an_group w).reversible.toProbeSum.total nc j'
  have mp := raq_neg_add w cn (raq_neg_add w an' bn add jj) all' pp
  exact ⟨x,u,y,z,v,t,a,b,c,r,s',g,m,na,nb,nc,j',p',k,ab,ac,ba,bc,ca,cb,tri,rs,
      ⟨o,a,am_zero_left,xy,an'⟩,⟨o,b,am_zero_left,zt,bn⟩,⟨o,c,am_zero_left,vu,cn⟩,
      add,all',jj,pp,mp,det,(ag_rows w am_refl am_refl nk).mp sum,
      fun _ _ rh => gram_characteristic w tri rs rh⟩

#print axioms reach_minors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
