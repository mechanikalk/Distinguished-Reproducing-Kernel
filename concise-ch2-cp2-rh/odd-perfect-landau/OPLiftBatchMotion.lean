import OPLiftBatchLandau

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

variable {K L : X → X → X → Prop}

/-- For each prescribed initial segment the existing grid gives
    an actual first mark on every sufficiently long run. Its square
    returns at one or beyond the segment. The same square tests
    both faces and the same two products apply throughout. -/
theorem op_lift_batch_motion (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ b, rc_count Q e o b →
    ∃ d c R, IntrinsicSum Q e e d ∧ rc_count Q e o c ∧ (¬ SameRow Q c o) ∧
      rc_count Q e o R ∧ (¬ SameRow Q R o) ∧
    ∀ m, rc_count Q e o m → Within Q e o R m →
    ∃ k u U z g V, am_mul Q e o c m k ∧ am_mul Q e o d k u ∧
      OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
      (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
        CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V ∧
    ∃ j x a n p h q A B, OPResidueBand Q e o k j ∧ am_mul Q e o d j x ∧
      Smaller Q e o b x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
      OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
      CountPrime Q e o p ∧ Smaller Q e o u p ∧ am_mul Q e o p p h ∧
      rc_count Q e o q ∧ am_mul Q e o p q n ∧ Smaller Q e o q p ∧
      (SameRow Q q e ∨ Smaller Q e o b q) ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e) ∧
      pmv_pair Q A B ∧ A e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
      RowMoved Q (rc_count Q e o) A n ∧
      CountDvd Q e o p U ∧ (¬ CountDvd Q e o h U) ∧ CountDvd Q e o p V ∧
      (CountDvd Q e o h V ↔ SameRow Q q e) ∧ (OPCompactMark Q K x p A ↔ CountDvd Q e o h V) ∧
      (OPPartnerMark Q e o L x A ↔ CountDvd Q e o h V) ∧
      ∀ t s F W, rc_count Q e o t → Smaller Q e o t p → am_mul Q e o z t s →
        IntrinsicSum Q s d F → OPBatch Q e o F o k W →
        CountDvd Q e o p W ∧ (CountDvd Q e o h W ↔ SameRow Q t q) := by
  intro b hb
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨r,be⟩ := plus b e
  have hd := rc_succ one two
  have nd := roc_live w one two
  have hr := rc_succ hb be
  have nr := roc_live w hb be
  obtain ⟨s,hs,ls⟩ := cd_mul w (rc_succ (rc_succ hd three) four) hr
  obtain ⟨_,_,ds,_⟩ := rpow_total w (cd_axis w hd) hs
  obtain ⟨c,hc,nc,_,cover⟩ := op_short_cover w two three four hr nr ls ds
  obtain ⟨F,H,R,cc,ee,hR,nR,scan⟩ := op_grid_motion w kr lr hi c e hc nc one (am_one_live w)
  have dc := (ri_double w two).mpr cc
  refine ⟨d,c,R,two,hc,nc,hR,nR,?_⟩
  intro m hm low
  obtain ⟨k,hk,cm⟩ := cd_mul w hc hm
  obtain ⟨U,z,g,V,base,hz,lock,zd,unit⟩ := op_lift_batch_exists w two hk
  obtain ⟨j,x,a,n,p,q,u,v,y,A,B,hj,nj,jm,fj,xx,ae,ret,nn,first,hp,hq,pq,fm,hu,vp,_,_,
    pair,ep,imm,hit,_,compact,partner⟩ := scan m hm low
  obtain ⟨J,hJ,cj⟩ := cd_mul w hc hj
  have band : OPResidueBand Q e o k J :=
    ⟨hJ,aq_live w cj nc nj,op_within_mul w hc jm cj cm⟩
  have dj := op_reassociate w dc cj fj
  have dk := op_reassociate w dc cm fm
  have hx := count_mul w hd hJ dj
  have nx := aq_live w dj nd band.2.1
  have hv := count_mul w hd hk dk
  have uv : Within Q e o u v :=
    ⟨u,hv,(ri_double w ee).mp hu⟩
  have up := op_limit_strict w hv hp.1 uv vp
  have cf : CountDvd Q e o c F := ⟨d,hd,aq_comm w dc (cd_axis w hc)⟩
  have cx : CountDvd Q e o c x := cd_trans w cf ⟨j,hj,fj⟩
  have rx := cd_trans w (cover r hr nr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) cx
  have bx := (op_bound w hx hb).resolve_left fun xb =>
    read_no_back w ⟨e,one,am_one_live w,be⟩ (within_trans w (divisor_within w hr nx rx) xb)
  have nq : ¬ SameRow Q q o := fun qo => nn ((am_zero w pq).mpr (.inr qo))
  have qn : CountDvd Q e o q n := ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
  have exclude : ∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e := by
    intro y hy yq yb
    have ny : ¬ SameRow Q y o := by
      obtain ⟨_,_,mul⟩ := yq
      exact fun yo => nq ((am_zero w mul).mpr (.inl yo))
    exact (op_column_omit w hx cx xx ae).1 y hy
      (cover y hy ny (within_trans w yb ⟨e,one,be⟩)) (cd_trans w yq qn)
  have gap : SameRow Q q e ∨ Smaller Q e o b q :=
    (op_bound w hq hb).elim (fun le => .inl (exclude q hq (cd_self w hq) le)) (fun gt => .inr gt)
  have pu := cd_trans w (show CountDvd Q e o p n from ⟨q,hq,pq⟩)
    (op_batch_include w hd (rc_null am_refl) base band dj
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1 xx ae)
  obtain ⟨h,_,pp⟩ := cd_mul w hp.1 hp.1
  have key := lock p h hp pu pp
  obtain ⟨pv,once,qp,square,_,_⟩ := op_lift_batch_read w two dk base hz zd unit hp up pp key
    band dj xx ae hq pq
  refine ⟨k,u,U,z,g,V,cm,dk,base,hz,lock,zd,unit,J,x,a,n,p,h,q,A,B,band,dj,bx,xx,ae,ret,nn,
    first,hp,up,pp,hq,pq,qp,gap,exclude,pair,ep,imm,hit,pu,once,pv,square,
    compact.trans square.symm,partner.trans square.symm,?_⟩
  intro t s F W ht tp zt sd prod
  obtain ⟨pw,res⟩ := op_lift_batch_step w two dk hp up pp band dj xx ae hq pq hz key ht zt sd prod
  exact ⟨pw,res.trans ⟨residue_small_eq w hp.1 ht hq tp qp,residue_of_row w hp.1 hp.2.1 ht⟩⟩

#print axioms op_lift_batch_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
