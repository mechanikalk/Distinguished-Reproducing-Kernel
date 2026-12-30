import OPLiftBatchAll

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

/-- Landau's fourth problem as a common square test on the
    two products at unbounded marks. -/
theorem op_lift_batch_landau (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ i, rc_count Q e o i → ∃ k u U z g V p h,
      rc_count Q e o k ∧ am_mul Q e o d k u ∧ OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
      (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
        CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V ∧
      CountPrime Q e o p ∧ Smaller Q e o u p ∧ Smaller Q e o i p ∧ am_mul Q e o p p h ∧
      CountDvd Q e o p U ∧ CountDvd Q e o h V) := by
  have one := count_one w
  have hd := rc_succ one two
  constructor
  · intro many i hi
    obtain ⟨l,ie⟩ := (an_group w).reversible.toProbeSum.total i e
    obtain ⟨x,a,n,hx,lx,xx,ae,hp⟩ := many l (rc_succ hi ie)
    have ex := op_limit_strict w one hx ⟨i,hi,an_swap w ie⟩ lx
    have nx : ¬ SameRow Q x o := fun xo => read_no_back w ex
      ⟨e,one,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
    obtain ⟨k,hk,dk⟩ := (cd_decide w hd hx).resolve_right fun odd => read_no_back w ex
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((op_square_odd w two hx odd xx ae).2.mp hp)⟩
    have nk : ¬ SameRow Q k o := fun ko => nx ((am_zero w dk).mpr (.inr ko))
    have band : OPResidueBand Q e o k k :=
      ⟨hk,nk,o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    obtain ⟨U,z,g,V,base,hz,lock,zd,unit⟩ := op_lift_batch_exists w two hk
    have pu := op_batch_include w hd (rc_null am_refl) base band dk
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1 xx ae
    obtain ⟨h,_,pp⟩ := cd_mul w hp.1 hp.1
    have xp := op_limit_strict w hx hp.1
      (divisor_within w hx (aq_live w xx nx nx) ⟨x,hx,xx⟩) ⟨e,one,am_one_live w,ae⟩
    obtain ⟨r,hr,_,ir⟩ := op_limit_strict w hi hx ⟨e,one,ie⟩ lx
    have ip := op_limit_strict w hi hp.1 ⟨r,hr,ir⟩ xp
    obtain ⟨_,_,_,first,_⟩ := op_lift_batch_read w two dk base hz zd unit hp xp pp
      (lock n h hp pu pp) band dk xx ae one (am_one_right w (cd_axis w hp.1))
    exact ⟨k,x,U,z,g,V,n,h,hk,dk,base,hz,lock,zd,unit,hp,xp,ip,pp,pu,first.mpr am_refl⟩
  intro many i hi
  obtain ⟨c,hc,ii⟩ := cd_mul w hi hi
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  obtain ⟨k,u,U,z,g,V,p,h,_,dk,base,hz,lock,zd,unit,hp,up,sp,pp,pu,hit⟩ := many s (rc_succ hc ce)
  obtain ⟨j,r,x,a,n,band,dr,ox,xx,ae,q,hq,pq⟩ := op_batch_hit w hd (rc_null am_refl) base hp pu
  have dj := am_move w dr am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w ox))
  have hx := count_mul w hd band.1 dj
  have nx := aq_live w dj (roc_live w one two) band.2.1
  obtain ⟨_,_,_,first,prime,_⟩ := op_lift_batch_read w two dk base hz zd unit hp up pp
    (lock p h hp pu pp) band dj xx ae hq pq
  have np := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl (first.mp hit)
  obtain ⟨v,hv,nv,sv⟩ := sp
  have sn : Smaller Q e o s n := ⟨v,hv,nv,(ag_rows w am_refl am_refl np).mpr sv⟩
  exact ⟨x,a,n,hx,(op_double_band_order w hi ii ce hx nx xx ae).mp sn,xx,ae,prime.mp hit⟩

#print axioms op_lift_batch_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
