import OPInsideOwn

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

/-- At every sufficiently large side the supplied motion gives
    a nonzero return and the exact common divisor on that side.
    On the input side, missing the very same mark tests both faces. -/
theorem op_inside_motion (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∃ d r z, IntrinsicSum Q e e d ∧ IntrinsicSum Q d d r ∧ rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ m, rc_count Q e o m → (¬ SameRow Q m o) → Within Q e o z m →
    ∃ k G W j x a n p q u v A B H V,
      am_mul Q e o m m k ∧ OPGridRun Q e o (OPGridDist Q e o m) k G W ∧
      rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ OPResidueBand Q e o k j ∧
      am_mul Q e o d j x ∧ Within Q e o m x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
      OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
      CountPrime Q e o p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      am_mul Q e o d k u ∧ am_mul Q e o r u v ∧ Smaller Q e o v p ∧
      (¬ CountDvd Q e o p W) ∧ CountGCD Q e o W n q ∧ pmv_pair Q A B ∧ A e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
      RowMoved Q (rc_count Q e o) A n ∧
      OPGridRun Q e o (OPGridDist Q e o x) a H V ∧ rc_count Q e o V ∧ (¬ SameRow Q V o) ∧
      ((¬ CountDvd Q e o p V) ↔ SameRow Q q e) ∧
      (OPCompactMark Q K x p A ↔ ¬ CountDvd Q e o p V) ∧
      (OPPartnerMark Q e o L x A ↔ ¬ CountDvd Q e o p V) ∧
      ∃ c s t l b, DivisorRead Q e o n c s ∧ CountTotient Q e o n t ∧
        CountLength Q e o n l ∧ CountLength Q e o q b ∧ IntrinsicSum Q b e l ∧
        (OPColumnReturn Q e i x p ↔ ¬ CountDvd Q e o p V) ∧
        ((¬ CountDvd Q e o p V) ↔ SameRow Q l e) ∧
        ((¬ CountDvd Q e o p V) ↔ IntrinsicSum Q e e c) ∧
        ((¬ CountDvd Q e o p V) ↔ IntrinsicSum Q n e s) ∧
        ((¬ CountDvd Q e o p V) ↔ IntrinsicSum Q t e n) ∧
        ((¬ CountDvd Q e o p V) ↔ ∀ g, rc_count Q e o g → CountDvd Q e o g n →
          (CountDvd Q e o g W ↔ CountDvd Q e o g x)) := by
  obtain ⟨b,bb⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨d,r,z,two,br,hz,nz,scan⟩ := op_grid_motion w kr lr hi e b (count_one w) (am_one_live w)
    (rc_succ (count_one w) bb) (roc_live w (count_one w) bb)
  have bd := (an_group w).single bb two
  have dd := (ag_rows w bd bd am_refl).mp br
  refine ⟨d,r,z,two,dd,hz,nz,?_⟩
  intro m hm nm zm
  obtain ⟨k,_,mm⟩ := cd_mul w hm hm
  have zk := within_trans w zm (divisor_within w hm (aq_live w mm nm nm) ⟨m,hm,mm⟩)
  obtain ⟨j,x,a,n,p,q,u,v,y,A,B,hj,nj,jk,dj,xx,ae,ret,nn,first,hp,hq,pq,dk,ru,vp,rq,yx,
    pair,ep,imm,hit,_,left,right⟩ := scan k (count_mul w hm hm mm) zk
  obtain ⟨G,W,_,_,run,hW,nW,_⟩ := op_grid_exists w hm nm mm ((ri_double w two).mp dk)
  have band : OPResidueBand Q e o k j := ⟨hj,nj,jk⟩
  obtain ⟨mx,miss,gcd⟩ := op_inside_small w two dd hm nm mm run hW nW band dj xx ae
    hp hq pq dk ru vp rq yx
  have hx := count_mul w (rc_succ (count_one w) two) hj dj
  have nx := aq_live w dj (roc_live w (count_one w) two) nj
  obtain ⟨t,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  obtain ⟨H,V,_,_,own,hV,nV,_⟩ := op_grid_exists w hx nx xx aa
  have test := op_inside_own w two hx nx ⟨j,hj,dj⟩ xx ae own hV nV hp hq pq
  have cop := (op_column_omit w hx (cd_self w hx) xx ae).1
  obtain ⟨l,b,ln,lq,step,eq,agree,marks⟩ :=
    op_wide_agreement w hi hx (cd_self w hx) xx ae hp hq pq hW hx gcd cop
  obtain ⟨⟨c,s,r',_,read,phi,_⟩,all⟩ := count_agreement w n (rc_succ (count_mul w hx hx xx) ae) nn
  obtain ⟨le,ec,ns,tn⟩ := all c s r' l read phi ln
  have len := test.trans eq.symm
  have cover := len.trans le.symm
  have back := (marks A B pair ep imm).2
  exact ⟨k,G,W,j,x,a,n,p,q,u,v,A,B,H,V,mm,run,hW,nW,band,dj,mx,xx,ae,ret,nn,first,hp,hq,pq,
    dk,ru,vp,miss,gcd,pair,ep,imm,hit,own,hV,nV,test,left.trans test.symm,right.trans test.symm,
    c,s,r',l,b,read,phi,ln,lq,step,back.trans len.symm,len,cover.trans ec,cover.trans ns,
    cover.trans tn,len.trans agree⟩

#print axioms op_inside_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
