import OPCoverFresh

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

/-- Fix the interval first. Every positive count through the h-th
    power of the endpoint return misses a first mark in that interval. -/
theorem op_cover_first (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∃ h x c k l, rc_count Q e o h ∧ Smaller Q e o b h ∧ rc_count Q e o x ∧
      am_mul Q e o x x c ∧ IntrinsicSum Q c e k ∧ rpow_at Q e o k h l ∧
      ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a l →
      ∃ y p u n q, rc_count Q e o y ∧ Smaller Q e o h y ∧ Within Q e o y x ∧
        CountEven Q e o y ∧ am_mul Q e o y y u ∧ IntrinsicSum Q u e n ∧
        CountPrime Q e o p ∧ Smaller Q e o y p ∧ (¬ CountDvd Q e o p a) ∧
        rc_count Q e o q ∧ am_mul Q e o p q n ∧
        (∀ j, Turn Q e o j → OPFirstRow Q e o j y p) ∧
        (Smaller Q e o b q ∨ SameRow Q n p ∧
          (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i b → CountDvd Q e o i y)) := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨g,a,z,t,h,m,l,r,x,j,y,c,k,u,n,v,hg,ng,bg,dg,all,da,gg,zz,tt,th,hl,gr,_,
    ax,xg,jl,dy,xx,ck,yy,un,gv,kv,nv,bh⟩ := op_scan_parameters w two hb
  have hd := rc_succ (count_one w) two
  have ha := count_mul w hd hg da
  have hz := count_mul w hg hg gg
  have ht := count_mul w hz hz zz
  have hh := count_mul w ht ht tt
  have hm := count_mul w ht hh th
  have nz := aq_live w gg ng ng
  have nt := aq_live w zz nz nz
  obtain ⟨s,short⟩ := op_batch_exists w hd (rc_null am_refl) hh
  obtain ⟨f',long⟩ := op_batch_exists w ha (rc_null am_refl) hm
  have hx := count_mul w ha hm ax
  have hk := rc_succ (count_mul w hx hx xx) ck
  obtain ⟨l',_,kl,_⟩ := rpow_total w (cd_axis w hk) hh
  obtain ⟨v',_,vh,_⟩ := rpow_total w (cd_axis w (op_period_power_count w hg gv)) hh
  refine ⟨h,x,c,k,l',hh,bh,hx,xx,ck,kl,?_⟩
  intro a' he ne il
  obtain ⟨p,hp,pf,miss,fresh⟩ := op_cover_fresh w two dg hh (aq_live w tt nt nt) hm da gg zz gr th
    dy yy un gv nv ax xx ck kv short long he ne vh (within_trans w il (op_pow_base w hk kl vh kv))
  obtain ⟨i,b',n',hi,_,di,si,ip,ii,be,hit,cut⟩ :=
    op_scan_root w two hg ng da hh short hm long ax hp pf miss
  obtain ⟨q,hq,pq⟩ := id hit
  obtain ⟨j',hj',dj⟩ := id di
  have ix := op_cover_endpoint w two ha ⟨g,hg,da⟩ hm long ax hp pf hi di ip ii be hit
  exact ⟨i,p,b',n',q,hi,si,ix,⟨j',hj',(ri_double w two).mp dj⟩,ii,be,hp,ip,fresh,hq,pq,
    fun _ turn => (op_first_row_test w turn two hi di ii be).mpr ⟨hp,ip,hit⟩,
    op_scan_ratio w hb bg all hh hl (count_mul w ha hm ax) xg jl hi si ii be hp hq pq cut⟩

#print axioms op_cover_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
