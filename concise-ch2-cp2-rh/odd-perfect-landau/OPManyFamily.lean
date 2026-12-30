import OPManyMark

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

/-- Enlarge the fixed step once to omit every nonunit through
    b. Read all the selected inputs in the full even scan. -/
theorem op_many_family {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ r Z, rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ m, rc_count Q e o m → Within Q e o Z m →
    ∃ k u v, rc_count Q e o k ∧ am_mul Q e o d k u ∧ am_mul Q e o r m u ∧
      am_mul Q e o r u v ∧ Within Q e o m u ∧ Within Q e o u v ∧
    ∃ q S P', OPResidueBand Q e o m q ∧ OPRowProduct Q e o S H P' ∧
      (SameRow Q q e ∨ Smaller Q e o b q) ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e) ∧
      ∀ p, S p → CountPrime Q e o p ∧ Smaller Q e o v p ∧
        ∃ j x a n, OPResidueBand Q e o k j ∧ am_mul Q e o d j x ∧
          Smaller Q e o b x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p q n := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨s,hs,six⟩ := cd_mul w ht hd
  obtain ⟨u',hu',eighteen⟩ := cd_mul w hs ht
  obtain ⟨i,hi,eight⟩ := cd_mul w hl hd
  obtain ⟨j,hj,scale⟩ := cd_mul w hi hu'
  obtain ⟨l',be⟩ := (an_group w).reversible.toProbeSum.total b e
  have ha := rc_succ hb be
  have na := roc_live w hb be
  obtain ⟨z,hz,la⟩ := cd_mul w hl ha
  obtain ⟨_,_,dz,_⟩ := rpow_total w (cd_axis w hd) hz
  obtain ⟨g,hg,ng,_,cover⟩ := op_short_cover w two three four ha na la dz
  obtain ⟨F,hF,dg⟩ := cd_mul w hd hg
  obtain ⟨J,r,Z,factor,fr,hZ,nZ,scan⟩ :=
    op_many_equal w two three four six eighteen eight scale hg ng dg hH nH
  have nj := aq_live w scale (aq_live w eight (roc_live w ht four) nd)
    (aq_live w eighteen (aq_live w six (roc_live w hd three) nd) (roc_live w hd three))
  have hr := count_mul w hF (count_mul w hj hH factor) fr
  have nr := aq_live w fr (aq_live w dg nd ng) (aq_live w factor nj nH)
  refine ⟨r,Z,hr,nr,hZ,nZ,?_⟩
  intro m hm low
  obtain ⟨h,hh,Hm⟩ := cd_mul w hH hm
  obtain ⟨K,hK,jh⟩ := cd_mul w hj hh
  obtain ⟨u,hu,fk⟩ := cd_mul w hF hK
  obtain ⟨v,_,ru⟩ := cd_mul w hr hu
  obtain ⟨q,S,P',band,prod,all⟩ := scan m h K u v hm low Hm jh fk ru
  obtain ⟨k,hk,gk⟩ := cd_mul w hg hK
  have dk := op_reassociate w dg gk fk
  have rm := am_compose w fr (am_compose w factor Hm jh) fk
  have nm : ¬ SameRow Q m o := by
    intro mo
    obtain ⟨y,hy,zy⟩ := low
    exact nZ (ro_proper w (roc_nonnegative w hZ) (roc_nonnegative w hy)
      ((ag_rows w am_refl am_refl mo).mp zy)).1
  have nu := aq_live w rm nr nm
  refine ⟨k,u,v,hk,dk,rm,ru,divisor_within w hm nu ⟨r,hr,aq_comm w rm (cd_axis w hm)⟩,
    divisor_within w hu (aq_live w ru nr nu) ⟨r,hr,aq_comm w ru (cd_axis w hu)⟩,q,S,P',band,prod,?_⟩
  have cf : CountDvd Q e o g F := ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩
  have small : ∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e := by
    intro y hy yq yb
    obtain ⟨p,sp⟩ := op_crowd_row prod nH
    obtain ⟨hp,_,a,x,c,n,ak,fa,xx,ce,pq⟩ := all p sp
    have gx := cd_trans w cf (show CountDvd Q e o F x from ⟨a,ak.1,fa⟩)
    have ny : ¬ SameRow Q y o := by
      obtain ⟨_,_,mul⟩ := yq
      exact fun yo => band.2.1 ((am_zero w mul).mpr (.inl yo))
    exact (op_column_omit w (count_mul w hF ak.1 fa) gx xx ce).1 y hy
      (cover y hy ny (within_trans w yb ⟨e,one,be⟩))
      (cd_trans w yq ⟨p,hp.1,aq_comm w pq (cd_axis w band.1)⟩)
  refine ⟨(op_bound w band.1 hb).elim (fun le => .inl (small q band.1 (cd_self w band.1) le))
    (fun gt => .inr gt),small,?_⟩
  intro p sp
  obtain ⟨hp,vp,a,x,c,n,ak,fa,xx,ce,pq⟩ := all p sp
  have gx := cd_trans w cf (show CountDvd Q e o F x from ⟨a,ak.1,fa⟩)
  have ax := cd_trans w (cover l' ha na ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) gx
  have nx := aq_live w fa (aq_live w dg nd ng) ak.2.1
  have bx := (op_bound w (count_mul w hF ak.1 fa) hb).resolve_left fun xb =>
    read_no_back w ⟨e,one,am_one_live w,be⟩ (within_trans w (divisor_within w ha nx ax) xb)
  obtain ⟨j',hj',ga⟩ := cd_mul w hg ak.1
  exact ⟨hp,vp,j',x,c,n,⟨hj',aq_live w ga ng ak.2.1,op_within_mul w hg ak.2.2 ga gk⟩,
    op_reassociate w dg ga fa,bx,xx,ce,pq⟩

#print axioms op_many_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
