import BKStride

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- For n = m q + r, the stride total weights the preceding total by
    m − (r+1) and the current one by r+1. Before the first hit both
    endpoints are blank. The two first scans have the same value u. -/
def BKInterp (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n m v : X) : Prop :=
  ∃ i q r s t A B a b u,
    rc_count Q e o i ∧ ((SameRow Q i o ∧ SameRow Q q o) ∨ IntrinsicSum Q i e q) ∧
    CountDivision Q e o m n q r ∧ IntrinsicSum Q r e t ∧
    rc_count Q e o s ∧ IntrinsicSum Q s t m ∧
    BOTotal Q e o F i A ∧ BOTotal Q e o F q B ∧
    BOScan Q e o F o q u ∧ BOScan Q e o (BKStride Q e o F m) o n u ∧
    IntrinsicSum Q A u B ∧ am_mul Q e o s A a ∧ am_mul Q e o t B b ∧ IntrinsicSum Q a b v

/-- When the left weight is spent, move to the next pair of endpoints.
    Otherwise transfer one unit of weight between the same endpoints. -/
theorem bk_interp_step (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hn : rc_count Q e o n) (prev : BKInterp Q e o F n m v)
    (nz : IntrinsicSum Q n e z)
    (advance : ∀ y, BOScan Q e o (BKStride Q e o F m) o z y → IntrinsicSum Q v y V) :
    BKInterp Q e o F z m V := by
  obtain ⟨i,q,r,s,t,A,B,a,b,u,hi,iq,⟨hq,hr,_,d,mq,dr⟩,re,hs,st,
    old,cur,first,stride,Au,sa,tb,ab⟩ := prev
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have dz := cd_zero w (rc_succ hn nz) (show SameRow Q o o from am_refl)
  have dt := az_rotate w dr re nz
  rcases rc_cases hs with so|⟨j,hj,js⟩
  · have tm := (rc_add_zero w so).mp (an_swap w st)
    obtain ⟨l,ql⟩ := plus q e
    have hl := rc_succ hq ql
    obtain ⟨p,mp,_⟩ := am_total w (cd_axis w hm) l
    have ml := am_move w mp am_refl am_refl (grp.single
      (ag_distrib w ql mq (am_one_right w (cd_axis w hm)) mp)
      ((ag_rows w am_refl tm am_refl).mp dt))
    obtain ⟨x,fx⟩ := data.1 l hl (roc_live w hq ql)
    obtain ⟨y,uy⟩ := plus u x
    obtain ⟨C,By⟩ := plus B y
    have dl := cd_zero w hl (show SameRow Q o o from am_refl)
    have next := bo_next hq first ql (.inl ⟨dl,x,fx,uy⟩)
    have total : BOTotal Q e o F l C := bo_next hq cur ql (.inl ⟨dl,y,next,By⟩)
    have over := bo_next hn stride nz (.inl ⟨dz,x,.inl ⟨l,hl,ml,fx⟩,uy⟩)
    have ao := (am_zero w sa).mpr (.inl so)
    have mB := am_move w tb tm am_refl ((rc_add_zero w ao).mp (an_swap w ab))
    obtain ⟨j,hj,jm⟩ := (rc_cases hm).resolve_left nm
    obtain ⟨a',jB,_⟩ := am_total w (cd_axis w hj) B
    exact ⟨q,l,o,j,e,B,C,a',C,y,hq,.inr ql,
      ⟨hl,rc_null am_refl,⟨m,hm,nm,(zero m).1⟩,z,ml,(zero z).2⟩,
      (zero e).1,hj,jm,cur,total,next,over,By,jB,am_one_left,
      az_rotate w (ad_right w grp jm jB am_one_left mB) By (advance y over)⟩
  have div : CountDivision Q e o m z q t :=
    ⟨hq,rc_succ hr re,⟨s,hs,roc_live w hj js,an_swap w st⟩,d,mq,dt⟩
  have miss : ¬ CountDvd Q e o m z := by
    rintro ⟨k,hk,mk⟩
    have hit : CountDivision Q e o m z k o :=
      ⟨hk,rc_null am_refl,⟨m,hm,nm,(zero m).1⟩,z,mk,(zero z).2⟩
    exact roc_live w hr re (residue_unique w hm div hit).2
  have over := bo_next hn stride nz (.inl ⟨dz,o,.inr ⟨miss,am_refl⟩,(zero u).2⟩)
  obtain ⟨l,tl⟩ := plus t e
  obtain ⟨a',jA,_⟩ := am_total w (cd_axis w hj) A
  obtain ⟨b',lB,_⟩ := am_total w (cd_axis w (rc_succ (rc_succ hr re) tl)) B
  obtain ⟨c,au⟩ := plus a u
  have cb := an_swap w (az_rotate w (an_swap w ab) au (advance u over))
  have left := az_rotate w (ad_right w grp js jA am_one_left sa) Au au
  have right := ad_right w grp tl tb am_one_left lB
  exact ⟨i,q,t,j,l,A,B,a',b',u,hi,iq,div,tl,hj,az_rotate w js (an_swap w tl) st,
    old,cur,first,over,Au,jA,lB,az_rotate w left (an_swap w right) cb⟩

#print axioms BKInterp
#print axioms bk_interp_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
