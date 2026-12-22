import ParticleHermitian
import ParticleExchange
import ParticleIncrements

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}

/-- Multiply a response by the adjoint of the test reading, then
    apply the report weight. -/
def WeightedTerm (Q : X → X → Prop) (e o m x a z : X) : Prop :=
  ∃ i h, am_star Q e o x i ∧ am_mul Q e o i a h ∧ am_mul Q e o m h z

/-- Pair four test readings with four responses at the measured
    report counts. Add the first two and the last two, then combine. -/
def ReportPairing (Q : X → X → Prop) (e o r t k a b c d A E F G z : X) : Prop :=
  ∃ i j n p h l, WeightedTerm Q e o e a A i ∧ WeightedTerm Q e o r b E j ∧
    WeightedTerm Q e o t c F n ∧ WeightedTerm Q e o k d G p ∧
    IntrinsicSum Q i j h ∧ IntrinsicSum Q n p l ∧ IntrinsicSum Q h l z

theorem particle_weighted_total (w : rw_marked Q e o f M D₀ P)
    (rm : Aligned Q e m) (rx : Aligned Q e x) (a : X) :
    ∃ z, WeightedTerm Q e o m x a z := by
  obtain ⟨i,ri,xi,_⟩ := am_star_total w rx
  obtain ⟨h,ia,_⟩ := am_total w ri a
  obtain ⟨z,mh,_⟩ := am_total w rm h
  exact ⟨z,i,h,xi,ia,mh⟩

theorem particle_weighted_congr (w : rw_marked Q e o f M D₀ P)
    (left : WeightedTerm Q e o m x a p) (right : WeightedTerm Q e o m x b q)
    (ab : SameRow Q a b) : SameRow Q p q := by
  obtain ⟨_,_,xi,ia,mh⟩ := left
  obtain ⟨_,_,xj,jb,ml⟩ := right
  exact am_congr w mh ml am_refl (am_congr w ia jb (am_star_congr w xi xj am_refl) ab)

theorem particle_weighted_sum (w : rw_marked Q e o f M D₀ P)
    (left : WeightedTerm Q e o m x a p) (right : WeightedTerm Q e o m x b q)
    (ab : IntrinsicSum Q a b c) :
    ∃ z, WeightedTerm Q e o m x c z ∧ IntrinsicSum Q p q z := by
  obtain ⟨i,_,xi,ia,mh⟩ := left
  obtain ⟨_,_,xj,jb,ml⟩ := right
  have ib := am_move w jb (am_star_congr w xj xi am_refl) am_refl am_refl
  obtain ⟨v,ic,_⟩ := am_total w (ad_axis w ia) c
  obtain ⟨z,mv,_⟩ := am_total w (ad_axis w mh) v
  exact ⟨z,⟨i,v,xi,ic,mv⟩,ag_distrib w (ag_distrib w ab ia ib ic) mh ml mv⟩

/-- An edge contributes exactly the two weighted terms of its
    directed responses, regardless of their representatives. -/
theorem particle_edge_terms (w : rw_marked Q e o f M D₀ P)
    (first : ExchangeGap Q e o u a b A) (second : ExchangeGap Q e o d b a B)
    (left : WeightedTerm Q e o m x A p) (right : WeightedTerm Q e o n y B q) :
    ExchangeForm Q e o m n u d x y a b z ↔ IntrinsicSum Q p q z := by
  constructor
  · rintro ⟨i,j,xi,yj,A',B',r,s,h,l,⟨_,ba,ua⟩,⟨_,ab,db⟩,ir,js,mr,ns,hl⟩
    obtain ⟨_,ba',ua'⟩ := first
    obtain ⟨_,ab',db'⟩ := second
    have aa := am_congr w ua ua' am_refl ((an_group w).cancel ba ba' am_refl)
    have bb := am_congr w db db' am_refl ((an_group w).cancel ab ab' am_refl)
    have hp := particle_weighted_congr w ⟨i,r,xi,ir,mr⟩ left aa
    have lq := particle_weighted_congr w ⟨j,s,yj,js,ns⟩ right bb
    exact (ag_rows w hp lq am_refl).mp hl
  intro pq
  obtain ⟨i,r,xi,ir,mr⟩ := left
  obtain ⟨j,s,yj,js,ns⟩ := right
  exact ⟨i,j,xi,yj,A,B,r,s,p,q,first,second,ir,js,mr,ns,pq⟩

/-- The four report terms of the action give the sum of its
    three edge forms. The identity holds before imposing balance. -/
theorem particle_pairing_edges (w : rw_marked Q e o f M D₀ P)
    (rr : Aligned Q e r) (rt : Aligned Q e t) (rk : Aligned Q e k)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (act : ExchangeAction Q e o U t U k k t I J N W A E F G) :
    ReportPairing Q e o r t k a b c d A E F G z ↔
      ∃ x y v p, ExchangeForm Q e o e r U t a b I J x ∧ ExchangeForm Q e o r t U k b c J N y ∧
        ExchangeForm Q e o t k k t c d N W v ∧ IntrinsicSum Q x y p ∧ IntrinsicSum Q p v z := by
  obtain ⟨gA,⟨L,M',gL,gM,lm⟩,⟨P',R,gP,gR,pr⟩,gG⟩ := act
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,wa⟩ := particle_weighted_total w am_unit ra A
  obtain ⟨j,wl⟩ := particle_weighted_total w rr rb L
  obtain ⟨j',wm⟩ := particle_weighted_total w rr rb M'
  obtain ⟨n,wp⟩ := particle_weighted_total w rt rc P'
  obtain ⟨n',wr⟩ := particle_weighted_total w rt rc R
  obtain ⟨l,wg⟩ := particle_weighted_total w rk rd G
  obtain ⟨b',we,jj⟩ := particle_weighted_sum w wl wm lm
  obtain ⟨c',wf,nn⟩ := particle_weighted_sum w wp wr pr
  obtain ⟨h,ib⟩ := add i b'
  obtain ⟨k',cl⟩ := add c' l
  obtain ⟨x,ij⟩ := add i j
  obtain ⟨y,jn⟩ := add j' n
  obtain ⟨v,nl⟩ := add n' l
  obtain ⟨p,xy⟩ := add x y
  have hn := particle_regroup w (particle_regroup w ij jj ib) jn xy
  have nv := az_rotate w nn nl cl
  constructor
  · rintro ⟨_,_,_,_,_,_,wa',we',wf',wg',ib',cl',sum⟩
    have hh := (an_group w).single ((ag_rows w (particle_weighted_congr w wa' wa am_refl)
      (particle_weighted_congr w we' we am_refl) am_refl).mp ib') ib
    have kk := (an_group w).single ((ag_rows w (particle_weighted_congr w wf' wf am_refl)
      (particle_weighted_congr w wg' wg am_refl) am_refl).mp cl') cl
    exact ⟨x,y,v,p,(particle_edge_terms w gA gL wa wl).mpr ij,
      (particle_edge_terms w gM gP wm wp).mpr jn,(particle_edge_terms w gR gG wr wg).mpr nl,
      xy,particle_regroup w hn nv ((ag_rows w hh kk am_refl).mp sum)⟩
  rintro ⟨_,_,_,_,first,middle,last,xy',sum⟩
  have xx := (an_group w).single ((particle_edge_terms w gA gL wa wl).mp first) ij
  have yy := (an_group w).single ((particle_edge_terms w gM gP wm wp).mp middle) jn
  have vv := (an_group w).single ((particle_edge_terms w gR gG wr wg).mp last) nl
  have pp := (an_group w).single ((ag_rows w xx yy am_refl).mp xy') xy
  exact ⟨i,b',c',l,h,k',wa,we,wf,wg,ib,cl,az_rotate w hn nv ((ag_rows w pp vv am_refl).mp sum)⟩

#print axioms WeightedTerm
#print axioms ReportPairing
#print axioms particle_weighted_total
#print axioms particle_weighted_congr
#print axioms particle_weighted_sum
#print axioms particle_edge_terms
#print axioms particle_pairing_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
