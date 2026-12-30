import OPManyFamily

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

/-- A positive family of prescribed size, one actual square hit
    for its product, and one test for all its original motions.
    The band varies after the step and the cutoff are fixed. -/
theorem op_many_motion (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
    ∃ d r Z, IntrinsicSum Q e e d ∧ rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ m, rc_count Q e o m → Within Q e o Z m →
    ∃ k u v, rc_count Q e o k ∧ am_mul Q e o d k u ∧ am_mul Q e o r m u ∧
      am_mul Q e o r u v ∧ Within Q e o m u ∧ Within Q e o u v ∧
    ∃ U z g V, OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
      (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
        CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V ∧
    ∃ q S P' Y, OPResidueBand Q e o m q ∧ OPRowProduct Q e o S H P' ∧
      (SameRow Q q e ∨ Smaller Q e o b q) ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e) ∧
    am_mul Q e o P' P' Y ∧
    (CountDvd Q e o Y V ↔ SameRow Q q e) ∧
    (∃ s F W, am_mul Q e o z q s ∧ IntrinsicSum Q s d F ∧ OPBatch Q e o F o k W ∧ CountDvd Q e o Y W) ∧
    (∀ t s F W, rc_count Q e o t → Within Q e o t m → am_mul Q e o z t s →
      IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o Y W ↔ SameRow Q t q)) ∧
    ∀ p, S p → CountPrime Q e o p ∧ Smaller Q e o v p ∧ CountDvd Q e o p U ∧
      ∃ j x a n, OPResidueBand Q e o k j ∧ am_mul Q e o d j x ∧
        Smaller Q e o b x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p q n ∧
        OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
        (CountPrime Q e o n ↔ CountDvd Q e o Y V) ∧
        ∃ A B, pmv_pair Q A B ∧ A e p ∧
          ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
          RowMoved Q (rc_count Q e o) A n ∧
          (OPCompactMark Q K x p A ↔ CountDvd Q e o Y V) ∧
          (OPPartnerMark Q e o L x A ↔ CountDvd Q e o Y V) := by
  intro b H hb hH nH
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  have hd := rc_succ (count_one w) two
  obtain ⟨r,Z,hr,nr,hZ,nZ,run⟩ := op_many_family w two three four hb hH nH
  refine ⟨d,r,Z,two,hr,nr,hZ,nZ,?_⟩
  intro m hm low
  obtain ⟨k,u,v,hk,dk,rm,ru,mu,uv,q,S,P',band,prod,gap,small,all⟩ := run m hm low
  obtain ⟨U,z,g,V,base,hz,lock,zd,unit⟩ := op_lift_batch_exists w two hk
  have hP := (op_row_counts w prod).2
  obtain ⟨Y,_,pp⟩ := cd_mul w hP hP
  have pu : ∀ p, S p → CountDvd Q e o p U := by
    intro p sp
    obtain ⟨_,_,j,x,a,n,bj,dj,_,xx,ae,pq⟩ := all p sp
    exact cd_trans w (show CountDvd Q e o p n from ⟨q,band.1,pq⟩)
      (op_batch_include w hd (rc_null am_refl) base bj dj
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1 xx ae)
  have hu := count_mul w hd hk dk
  have joint := op_many_joint w two hz zd unit prod nH pp band (by
    intro p sp
    obtain ⟨hp,vp,j,x,a,n,bj,dj,_,xx,ae,pq⟩ := all p sp
    have up := op_limit_strict w hu hp.1 uv vp
    refine ⟨hp,op_limit_strict w hm hp.1 mu up,?_⟩
    intro h square
    have key := lock p h hp (pu p sp) square
    obtain ⟨_,_,qp,first,_,_⟩ := op_lift_batch_read w two dk base hz zd unit hp up square key
      bj dj xx ae band.1 pq
    refine ⟨first,?_⟩
    intro t s F W ht tp zt sd scan
    exact (op_lift_batch_step w two dk hp up square bj dj xx ae band.1 pq hz key ht zt sd scan).2.trans
      ⟨residue_small_eq w hp.1 ht band.1 tp qp,residue_of_row w hp.1 hp.2.1 ht⟩)
  refine ⟨k,u,v,hk,dk,rm,ru,mu,uv,U,z,g,V,base,hz,lock,zd,unit,q,S,P',Y,band,prod,gap,small,
    pp,joint.1,joint.2.1,joint.2.2,?_⟩
  intro p sp
  obtain ⟨hp,vp,j,x,a,n,bj,dj,bx,xx,ae,pq⟩ := all p sp
  have hx := count_mul w hd bj.1 dj
  have nx := aq_live w dj (roc_live w (count_one w) two) bj.2.1
  have xp := op_limit_strict w hx hp.1 (op_within_mul w hd bj.2.2 dj dk)
    (op_limit_strict w hu hp.1 uv vp)
  exact ⟨hp,vp,pu p sp,j,x,a,n,bj,dj,bx,xx,ae,pq,op_many_mark w kr lr hi two hx nx
    ⟨j,bj.1,dj⟩ xx ae hp xp band.1 pq joint.1⟩

#print axioms op_many_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
