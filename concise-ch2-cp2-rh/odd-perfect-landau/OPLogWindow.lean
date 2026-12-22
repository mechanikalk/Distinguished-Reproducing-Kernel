import OPLogPack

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


/-- Fix a width and an exponent coefficient before either the
    lower bound or the repetition count. Every T above b gives
    R = WT and x ≤ 2^(CR), with Rx < p and Rq ≤ x on all copies. -/
theorem op_log_window {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hH : rc_count Q e o H) :
    ∃ W C, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ rc_count Q e o C ∧
    ∀ b T, rc_count Q e o b → rc_count Q e o T → Smaller Q e o b T →
    ∃ R D' Z, am_mul Q e o W T R ∧ am_mul Q e o C R D' ∧
      rpow_at Q e o d D' Z ∧ OPLogFamily Q e o d b H W T R Z := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨s,hs,six⟩ := cd_mul w ht hd
  obtain ⟨u',hu',eighteen⟩ := cd_mul w hs ht
  obtain ⟨i,hi,eight⟩ := cd_mul w hl hd
  obtain ⟨j,hj,scale⟩ := cd_mul w hi hu'
  obtain ⟨J,hJ,double⟩ := cd_mul w hj hd
  have nj := aq_live w scale (aq_live w eight (roc_live w ht four) nd)
    (aq_live w eighteen (aq_live w six (roc_live w hd three) nd) (roc_live w hd three))
  have nJ := aq_live w double nj nd
  obtain ⟨V,hV,fj⟩ := cd_mul w hl hJ
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,he⟩ := plus H e
  have hh := rc_succ hH he
  obtain ⟨H',sum⟩ := plus h H
  obtain ⟨h',K,N,m,y,c,g,F,U,Y,E,he',hK,nK,_,hN,kn,hm,nm,jb,ve,
      hg,ng,dg,cover,batch,jx,xy,uy,_⟩ :=
    op_space_width w two three four six eighteen eight scale double hV (count_add w hh hH sum)
  have twice := (rc_add_step w he sum).mpr he'
  obtain ⟨n,hn',hn⟩ := cd_mul w hh hK
  have dup := ad_right w (an_group w) twice hn hn hN
  have hF := count_mul w hd hg dg
  have nf := aq_live w dg nd ng
  have df : CountDvd Q e o d F := ⟨g,hg,dg⟩
  have gf : CountDvd Q e o g F := ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩
  have mc : Within Q e o m c := within_trans w ⟨V,hV,jb⟩ ⟨e,one,ve⟩
  have vc : Within Q e o V c := within_trans w ⟨m,hm,an_swap w jb⟩ ⟨e,one,ve⟩
  have small : ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a V → CountDvd Q e o a F :=
    fun a ha na av => cd_trans w (cover a ha na (within_trans w av vc)) gf
  have stride : ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a m → CountDvd Q e o a F :=
    fun a ha na am => cd_trans w (cover a ha na (within_trans w am mc)) gf
  obtain ⟨W,hW,fm⟩ := cd_mul w hF hm
  have nW := aq_live w fm nf nm
  obtain ⟨C,hC,scan⟩ := op_log_scan w two three four eight hF nf
  refine ⟨W,C,hW,nW,hC,?_⟩
  intro b T hb hT bt
  have nT : ¬ SameRow Q T o := fun to' =>
    read_no_back w bt ⟨b,hb,an_swap w ((rc_add_zero w to').mpr am_refl)⟩
  obtain ⟨R,hR,wt⟩ := cd_mul w hW hT
  have nR := aq_live w wt nW nT
  have dr := cd_trans w df (cd_trans w (show CountDvd Q e o F W from ⟨m,hm,fm⟩)
    (show CountDvd Q e o W R from ⟨T,hT,wt⟩))
  obtain ⟨L,k,u,D',Z,r,a,hL,nL,rl,fk,cr,pw,ud,hr,nr,sq,da,side⟩ := scan R hR nR
  have hu := count_mul w hR hL rl
  have nu := aq_live w rl nR nL
  obtain ⟨v,_,ru⟩ := cd_mul w hR hu
  have uv := divisor_within w hu (aq_live w ru nR nu) ⟨R,hR,aq_comm w ru (cd_axis w hu)⟩
  obtain ⟨I,_,tl⟩ := cd_mul w hT hL
  obtain ⟨G,_,nt⟩ := cd_mul w hn' hT
  have mk := op_log_blocks w hm nf fm (op_reassociate w wt tl rl) fk
  obtain ⟨z,S,q,band,prod,all⟩ := op_log_block w two three four six eighteen eight scale double
    hJ nJ fj small hg ng dg hR nR dr hL nL rl fk ru hr nr sq da side hm nm hT nT hn' dup kn tl mk nt
  have tr := divisor_within w hT nR ⟨W,hW,aq_comm w wt (cd_axis w hT)⟩
  have rt := divisor_within w hR nu ⟨L,hL,rl⟩
  have br : Within Q e o b R := by
    obtain ⟨a,ha,_,ba⟩ := bt
    exact within_trans w ⟨a,ha,ba⟩ tr
  have bu := (op_bound w hu hb).resolve_left fun ub =>
    read_no_back w bt (within_trans w tr (within_trans w rt ub))
  obtain ⟨a',ha',bb⟩ := cd_mul w hb hb
  obtain ⟨B,be⟩ := plus a' e
  obtain ⟨x,_,rx⟩ := cd_mul w hR hb
  have ax := op_within_mul w hb br bb (aq_comm w rx (cd_axis w hb))
  have le := op_many_succ w (op_limit_strict w ha' (count_mul w hR hu ru) ax
    (op_growth_three_scale w hR nR bu rx ru)) be
  exact ⟨R,D',Z,wt,cr,pw,op_log_pack w two hg dg hF nf df fk uv stride fm batch hm hH hK nK
    he hn jx xy uy hb bb be le prod hR ru ud hT nT nt band mk all⟩

#print axioms op_log_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
