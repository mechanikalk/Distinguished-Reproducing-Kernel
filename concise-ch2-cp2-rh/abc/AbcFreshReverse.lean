import AbcFreshBound
import AbcFreshDescent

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

variable {E N : X}

/-- A bound on the whole chain at 2k+1 controls each new factor at k.
    Use the next height. Its radical divides six times the two
    successive contributions and the old contribution is at most c. -/
theorem abc_chain_to_fresh (w : rw_marked Q e o f M D P)
    (base : AbcChainBase Q e o d a h E N m)
    (all : AbcChainBound Q e o d N) : AbcFreshBound Q e o d N := by
  intro k hk _
  obtain ⟨two,three,dd,dh,tt,dt⟩ := (show AbcChainBase Q e o d a h E N m from base)
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hE := count_mul w hd (count_mul w hd hd dd) dh
  have hm := count_mul w hd (rc_succ hd three) dt
  have nm := aq_live w dt nd (roc_live w hd three)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨K,kk⟩ := plus k k
  obtain ⟨J,kJ⟩ := plus K e
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨L,ll⟩ := plus l l
  have jk := (rc_add_step w kl (an_swap w ((rc_add_step w kl kk).mpr kJ))).mp ll
  obtain ⟨H,hH,nH,lim⟩ := all J (rc_succ (count_add w hk hk kk) kJ)
    (roc_live w (count_add w hk hk kk) kJ)
  obtain ⟨x,ml,hx,nx,_⟩ := abc_power w hm nm (rc_succ hk kl)
  obtain ⟨T,hT,HT⟩ := cd_mul w hH hx
  refine ⟨T,hT,aq_live w HT nH nx,?_⟩
  intro i t' r' other rad'
  obtain ⟨_,_,_,_,du,_,_,_⟩ := (show AbcFresh Q e o d N i t' from other)
  have hi := rpow_count du
  obtain ⟨j,ij⟩ := plus i e
  obtain ⟨u,b,c,v,s,stage⟩ := abc_stage_exists w base hi
  obtain ⟨U,B,C,V,S,next⟩ := abc_stage_exists w base (rc_succ hi ij)
  obtain ⟨t,r,fresh,nt,_,_,_,_,_,rad,sr,cc,tc⟩ := abc_stage_step w base stage ij next
  have vs := stage.2.2.1
  obtain ⟨_,_,point,_,_⟩ := abc_odd_point w two three dd dh tt dt stage.1 vs
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨dU,_,hv,nv,_,eb,g,eu,gv⟩ := stage.1
  have vb : CountDvd Q e o v b :=
    ⟨g,count_mul w hE (abc_power_count w hd dU) eu,aq_comm w gv (cd_axis w hv)⟩
  have sv := divisor_within w vs.1 nv ((vs.2 v hv).mpr fun _ _ _ _ p => p)
  have sc := within_trans w sv (within_trans w (divisor_within w hv point.2.2.2.1 vb)
    (show Within Q e o b c from ⟨e,count_one w,an_swap w eb⟩))
  obtain ⟨n,R,pt,_,div⟩ := abc_odd_point w two three dd dh tt dt next.1 next.2.2.1
  obtain ⟨_,_,_,_,hR,_⟩ := abc_positive w pt
  have large := lim j U B C n R next.1.1 next.1.2.1 pt
  have ns := ((abc_radical_iff w hv nv).mp vs).2.1
  have nr := ((abc_radical_iff w fresh.1 nt).mp rad).2.1
  have small := abc_fresh_descent w hm nm hc nc rad.1 nr hR vs.1 ns fresh.1 sc tc cc sr
    div kl ll jk hH nH ml HT large
  have same := abc_fresh_unique w nd fresh other am_refl
  exact abc_estimate_move w small same (abc_radical_unique w rad rad' same) am_refl

#print axioms abc_chain_to_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
