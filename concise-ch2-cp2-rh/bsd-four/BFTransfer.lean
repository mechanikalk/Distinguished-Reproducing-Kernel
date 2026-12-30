import BFCandidates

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
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Chords with one shared intersection preserve and reflect the
    comparison on the other two. We only cancel squares of live
    readings. The two lines can have different slopes and intercepts. -/
theorem bf_transfer (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (rw : ZRational Q e o W)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (rz : ZRational Q e o z) (rv : ZRational Q e o v)
    (one : BSLine Q e o a q c m d W x z) (two : BSLine Q e o a q c h b W y v) :
    BSAgree Q e o a x y ↔ BSAgree Q e o a z v := by
  obtain ⟨P',A,C,l,R,u,wP,xA,zC,PA,lC,_,hu,uu,nu⟩ := one.1
  obtain ⟨G,B,E,j,S,t,wG,yB,vE,GB,jE,_,ht,tt,_⟩ := two.1
  have ra := ad_axis w aa
  obtain ⟨hp,np,same⟩ := (bs_factors w ra na rw).2 _ wP
  obtain ⟨ha,nA,_⟩ := (bs_factors w ra na rx).2 _ xA
  obtain ⟨_,nB,_⟩ := (bs_factors w ra na ry).2 _ yB
  obtain ⟨hc,nC,_⟩ := (bs_factors w ra na rz).2 _ zC
  obtain ⟨_,nE,_⟩ := (bs_factors w ra na rv).2 _ vE
  have rA := bs_axis w ra ha
  have rC := bs_axis w ra hc
  obtain ⟨F,PG,_⟩ := am_total w (ad_axis w PA) G
  obtain ⟨J,AB,_⟩ := am_total w rA B
  obtain ⟨H,CE,_⟩ := am_total w rC E
  obtain ⟨L,lj,_⟩ := am_total w (ad_axis w lC) j
  obtain ⟨T,RT,_⟩ := am_total w (am_closed w lC rC) S
  have FJ := aq_quad w PA GB PG AB lj
  have LH := aq_quad w lC jE lj CE RT
  have PP := am_move w PG am_refl (am_rev (same _ wG)) am_refl
  have live := aq_live w PP np np
  have cancel := bs_strip w aa rs na live ⟨P',hp,PP⟩ FJ
  have square := (bs_strip w aa rs na (aq_live w uu nu nu) ⟨u,hu,uu⟩ RT).mpr ⟨t,ht,tt⟩
  have left := bs_agree w ra na rx ry xA yB AB
  have right := bs_agree w ra na rz rv zC vE CE
  constructor
  · intro yes
    have sq := cancel.mpr (left.mp yes)
    exact right.mpr ((bs_strip w aa rs na (aq_live w FJ live (aq_live w AB nA nB)) sq LH).mp square)
  intro yes
  have sq := right.mp yes
  have rE := bs_axis w ra ((bs_factors w ra na rv).2 _ vE).1
  exact left.mpr (cancel.mp ((bs_strip w aa rs na (aq_live w CE nC nE) sq
    (aq_comm w LH (am_closed w CE rE))).mp square))

#print axioms bf_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
