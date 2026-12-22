import OPManyFan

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

/-- One stride both rules out a nonunit common divisor at three
    distinct indices in a block and supplies H equal cofactors
    at marks lying in blocks with H large marks each. -/
theorem op_many_cross {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ m F r Z, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ rc_count Q e o F ∧ Smaller Q e o b F ∧
      CountDvd Q e o d F ∧ am_mul Q e o F m r ∧ rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F) ∧
      (∀ y z q a c g, IntrinsicSum Q y m z → rc_count Q e o q →
        OPNearHit Q e o F y z q a → OPNearHit Q e o F y z q c → OPNearHit Q e o F y z q g →
        (¬ SameRow Q a c) → (¬ SameRow Q a g) → (¬ SameRow Q c g) → SameRow Q q e) ∧
    ∀ L, rc_count Q e o L → Within Q e o Z L →
    ∃ k u v, am_mul Q e o m L k ∧ am_mul Q e o F k u ∧ am_mul Q e o r u v ∧
    ∃ q S P', OPResidueBand Q e o L q ∧ OPRowProduct Q e o S H P' ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e) ∧
      ∀ p, S p → (CountPrime Q e o p ∧ Smaller Q e o v p ∧
        ∃ a x c n, OPResidueBand Q e o k a ∧ am_mul Q e o F a x ∧
          am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ am_mul Q e o p q n) ∧
        ∃ a R y, OPResidueBand Q e o L a ∧ OPManyBlock Q e o F k v m p a ∧
          OPRowProduct Q e o R H y ∧ ∀ p', R p' → OPManyBlock Q e o F k v m p' a := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨s,hs,six⟩ := cd_mul w ht hd
  obtain ⟨u',hu',eighteen⟩ := cd_mul w hs ht
  obtain ⟨i,hi,eight⟩ := cd_mul w hl hd
  obtain ⟨j,hj,scale⟩ := cd_mul w hi hu'
  have nj := aq_live w scale (aq_live w eight (roc_live w ht four) nd)
    (aq_live w eighteen (aq_live w six (roc_live w hd three) nd) (roc_live w hd three))
  obtain ⟨J,hJ,double⟩ := cd_mul w hj hd
  obtain ⟨m,hm,jm⟩ := cd_mul w hJ hH
  have nm := aq_live w jm (aq_live w double nj nd) nH
  obtain ⟨a,ba⟩ := (an_group w).reversible.toProbeSum.total b e
  have ha := rc_succ hb ba
  have na := roc_live w hb ba
  obtain ⟨A,am⟩ := (an_group w).reversible.toProbeSum.total a m
  have hA := count_add w ha hm am
  have nA : ¬ SameRow Q A o := fun Ao => na (ro_proper w (roc_nonnegative w ha)
    (roc_nonnegative w hm) ((ag_rows w am_refl am_refl Ao).mp am)).1
  obtain ⟨z,hz,la⟩ := cd_mul w hl hA
  obtain ⟨_,_,dz,_⟩ := rpow_total w (cd_axis w hd) hz
  obtain ⟨g,hg,ng,_,cover⟩ := op_short_cover w two three four hA nA la dz
  obtain ⟨F,hF,dg⟩ := cd_mul w hd hg
  have gf : CountDvd Q e o g F := ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩
  have stride : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F :=
    fun i hi ni im => cd_trans w (cover i hi ni (within_trans w im ⟨a,ha,an_swap w am⟩)) gf
  have af := cd_trans w (cover a ha na ⟨m,hm,am⟩) gf
  have bf := (op_bound w hF hb).resolve_left fun fb => read_no_back w
    ⟨e,one,am_one_live w,ba⟩ (within_trans w (divisor_within w ha (aq_live w dg nd ng) af) fb)
  obtain ⟨r,Z,fr,hZ,nZ,scan⟩ :=
    op_many_fan w two three four six eighteen eight scale double jm hg ng dg hH nH
  refine ⟨m,F,r,Z,hm,nm,hF,bf,⟨g,hg,dg⟩,fr,hZ,nZ,stride,
    fun _ _ _ _ _ _ => op_near_three w hF stride,?_⟩
  intro L hL low
  obtain ⟨h,hh,HL⟩ := cd_mul w hH hL
  obtain ⟨k,hk,Jh⟩ := cd_mul w hJ hh
  obtain ⟨u,hu,fk⟩ := cd_mul w hF hk
  obtain ⟨v,_,ru⟩ := cd_mul w (count_mul w hF hm fr) hu
  obtain ⟨q,S,P',band,prod,all⟩ := scan L h k u v hL low HL Jh fk ru
  refine ⟨k,u,v,am_compose w jm HL Jh,fk,ru,q,S,P',band,prod,?_,all⟩
  intro y hy yq yb
  obtain ⟨p,sp⟩ := op_crowd_row prod nH
  obtain ⟨hp,_,i,x,c,n,ik,fi,xx,ce,pq⟩ := (all p sp).1
  have gx := cd_trans w gf (show CountDvd Q e o F x from ⟨i,ik.1,fi⟩)
  have ny : ¬ SameRow Q y o := by
    obtain ⟨_,_,mul⟩ := yq
    exact fun yo => band.2.1 ((am_zero w mul).mpr (.inl yo))
  exact (op_column_omit w (count_mul w hF ik.1 fi) gx xx ce).1 y hy
    (cover y hy ny (within_trans w yb (within_trans w ⟨e,one,ba⟩ ⟨m,hm,am⟩)))
    (cd_trans w yq ⟨p,hp.1,aq_comm w pq (cd_axis w band.1)⟩)

#print axioms op_many_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
