import OPTripleResidue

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

/-- When x+y+1=q, adding xy to either consecutive product gives
    the corresponding multiple of q. Both successors pass the same test. -/
theorem op_triple_mirror (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xe : IntrinsicSum Q x e z) (ye : IntrinsicSum Q y e l) (zy : IntrinsicSum Q z y q)
    (xz : am_mul Q e o x z a) (ae : IntrinsicSum Q a e u)
    (yl : am_mul Q e o y l b) (be : IntrinsicSum Q b e v)
    (qu : CountDvd Q e o q u) : CountDvd Q e o q v := by
  obtain ⟨g,_,xy⟩ := cd_mul w hx hy
  obtain ⟨r,_,qx⟩ := cd_mul w hq hx
  obtain ⟨s,_,qy⟩ := cd_mul w hq hy
  have ag := ag_distrib w zy xz xy (aq_comm w qx (cd_axis w hx))
  have gb := ad_right w (an_group w) (az_rotate w xe (an_swap w ye) zy)
    xy (aq_comm w yl (cd_axis w (rc_succ hy ye))) qy
  obtain ⟨i,us⟩ := (an_group w).reversible.toProbeSum.total u s
  have rv := raq_medial w ae gb ag (an_swap w be) us
  exact cd_diff w hq (rc_succ (count_mul w hy (rc_succ hy ye) yl) be) ⟨x,hx,qx⟩
    (cd_add w qu ⟨y,hy,qy⟩ us) rv

/-- Reduce the input below q. If its remainder is one modulo three,
    reflection gives a multiple of three since q+1 is a multiple of three.
    Either way the selected product is a multiple of three. -/
theorem op_triple_reduce (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (qe : IntrinsicSum Q q e i) (ti : CountDvd Q e o t i)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z) (prod : am_mul Q e o x z a)
    (ue : IntrinsicSum Q a e u) (qu : CountDvd Q e o q u) :
    ∃ y l r s, rc_count Q e o y ∧ IntrinsicSum Q y e l ∧ Within Q e o l q ∧
      am_mul Q e o y l r ∧ IntrinsicSum Q r e s ∧ CountDvd Q e o q s ∧ CountDvd Q e o t r := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,y,hk,hy,⟨g,hg,ng,yg⟩,b,qk,by'⟩ := residue_exists w hx hq nq
  obtain ⟨v,hv,vg⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨l,yl⟩ := plus y e
  have lv := bezout_translate w (an_swap w vg) yl yg
  have hl := rc_succ hy yl
  obtain ⟨r,_,yr⟩ := cd_mul w hy hl
  obtain ⟨s,re⟩ := plus r e
  have yx := residue_add_multiple w hy hq nq hk qk (an_swap w by')
  have lz := residue_add_right w hq nq yx (count_one w) yl xe
  have su := residue_add_right w hq nq (residue_mul w hq nq yx lz yr prod) (count_one w) re ue
  have qs := residue_dvd_transport w hq (residue_symm su) qu
  rcases op_triple_cases w two three hy yl with ty|unit|tl
  · exact ⟨y,l,r,s,hy,yl,⟨v,hv,lv⟩,yr,re,qs,cd_trans w ty ⟨l,hl,yr⟩⟩
  · have ht := count_prime_three w two three
    obtain ⟨j,le⟩ := plus l e
    have ld := residue_add_right w ht.1 ht.2.1 unit (count_one w) yl two
    have jt := residue_add_right w ht.1 ht.2.1 ld (count_one w) le three
    have tj := residue_dvd_transport w ht.1 (residue_symm jt) (cd_self w ht.1)
    have tv := cd_diff w ht.1 hv tj ti (bezout_translate w lv (an_swap w le) (an_swap w qe))
    have cg := rc_succ hv vg
    obtain ⟨m,_,vm⟩ := cd_mul w hv cg
    obtain ⟨n,me⟩ := plus m e
    exact ⟨v,g,m,n,hv,vg,⟨y,hy,an_swap w yg⟩,vm,me,
      op_triple_mirror w hq hy hv yl vg lv yr re vm me qs,cd_trans w tv ⟨g,cg,vm⟩⟩
  exact ⟨y,l,r,s,hy,yl,⟨v,hv,lv⟩,yr,re,qs,cd_trans w tl ⟨y,hy,aq_comm w yr (cd_axis w hl)⟩⟩

#print axioms op_triple_mirror
#print axioms op_triple_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
