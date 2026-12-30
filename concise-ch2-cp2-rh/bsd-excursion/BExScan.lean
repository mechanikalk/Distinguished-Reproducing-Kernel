import BSgReturn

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
variable {F : X → X → Prop} {h g : X}

/-- At each spacing, retain a positive index no larger than n that
    violates the signed power bound, or continue accumulating the cost.
    Only spacings m with r m ≤ n can contribute. -/
theorem bex_scan (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (blank : ∀ i y, rc_count Q e o i → Within Q e o i r → BOTotal Q e o F i y → SameRow Q y o)
    (np : rpow_at Q e o n b p) (cp : am_mul Q e o c p h)
    (kg : rpow_at Q e o k k g) (gh : am_mul Q e o g h d)
    (read : BOScan Q e o (BKAt Q e o F n) o i v) (jv : am_mul Q e o j v x) :
    BMoHigh Q e o F e n j c k b ∨
    ∃ q t y, rc_count Q e o q ∧ Within Q e o q i ∧
      am_mul Q e o r q t ∧ Within Q e o t n ∧ am_mul Q e o q d y ∧ BMoCap Q e o k x y := by
  have hk := rc_succ hl lk
  have hh := count_mul w hc (bmo_count w hn np) cp
  have hd := count_mul w (bmo_count w hk kg) hh gh
  have aj := am_star_axis w (whole_real w hj)
  have plus := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine read (fun a s => ∀ x, am_mul Q e o j s x →
    BMoHigh Q e o F e n j c k b ∨
    ∃ q t y, rc_count Q e o q ∧ Within Q e o q a ∧
      am_mul Q e o r q t ∧ Within Q e o t n ∧ am_mul Q e o q d y ∧ BMoCap Q e o k x y)
    ?_ ?_ x jv
  · intro a s ao so x js
    have xo := (am_zero w js).mpr (.inr so)
    exact .inr ⟨o,o,o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ao)⟩,
      am_zero_right w (cd_axis w hr),⟨n,hn,(zero n).1⟩,am_zero_left,
      o,o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xo⟩,
        bmo_zero w hl lk,bo_inside w⟩
  intro a m s z ha ih step add x jz
  have hm := rc_succ ha step
  have nm := roc_live w ha step
  obtain ⟨_,v',term,sv⟩ := add.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨u,js,_⟩ := am_total w aj s
  rcases ih u js with high|⟨q,t,y,hq,qa,rq,tn,qd,S,U,hS,uS,SU,Uy⟩
  · exact .inl high
  obtain ⟨p',hp',rm⟩ := cd_mul w hr hm
  rcases bds_bound w (.inl hp') hn with miss|use
  · have vo := brv_silent w data hr hn blank hm nm rm miss term
    have ux := am_congr w js jz am_refl ((rc_add_zero w vo).mp sv)
    obtain ⟨a',ha',ua⟩ := uS
    exact .inr ⟨q,t,y,hq,within_trans w qa ⟨e,count_one w,step⟩,rq,tn,qd,S,U,hS,
      ⟨a',ha',(ag_rows w ux am_refl am_refl).mp ua⟩,SU,Uy⟩
  obtain ⟨V,jV,_⟩ := am_total w aj v'
  rcases bmo_at w data hj hc hl lk sum (count_one w) hn hm nm
      (be_pos w hm nm) term jV np cp with high|⟨A,B,C,E,hA,VA,mB,AC,BC,cost⟩
  · exact .inl high
  obtain ⟨Q',qe⟩ := plus q e
  have hQ := rc_succ hq qe
  have le := bds_harmonic_add w qa (bo_inside w) qe step
  obtain ⟨T,_,rQ⟩ := cd_mul w hr hQ
  obtain ⟨Y,_,Qd⟩ := cd_mul w hQ hd
  obtain ⟨R,SA⟩ := plus S A
  obtain ⟨J,RJ,_⟩ := bmo_pow w (count_add w hS hA SA) hk
  exact .inr ⟨Q',T,Y,hQ,le,rQ,within_trans w (be_mono w hr le rQ rm) use,Qd,
    R,J,count_add w hS hA SA,bds_harmonic_add w uS VA (ag_distrib w sv js jV jz) SA,
    RJ,bmo_step w hl lk ha step hq qa qe hS hA SA hh kg gh SU qd Uy mB AC BC cost RJ Qd⟩

/-- When r ≥ k^k c, a violation of the square bound after one
    divisor pass supplies a signed power violation in the original
    totals through that very endpoint. -/
theorem bex_limit (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (kg : rpow_at Q e o k k g) (gc : am_mul Q e o g c a)
    (hr : rc_count Q e o r) (ar : Within Q e o a r)
    (blank : ∀ i y, rc_count Q e o i → Within Q e o i r → BOTotal Q e o F i y → SameRow Q y o)
    (hn : rc_count Q e o n)
    (total : BOTotal Q e o (BODiv Q e o F) n v) (jv : am_mul Q e o j v x)
    (sq : am_mul Q e o n n s) : BMoHigh Q e o F e n j c k b ∨ Within Q e o x s := by
  have hk := rc_succ hl lk
  have hg := bmo_count w hk kg
  have ha := count_mul w hg hc gc
  obtain ⟨p,np,hp⟩ := bmo_pow w hn (count_add w hl hk sum)
  obtain ⟨h,hh,cp⟩ := cd_mul w hc hp
  obtain ⟨d,_,gh⟩ := cd_mul w hg hh
  obtain ⟨u,read⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) hn
  have ju := am_move w jv am_refl (bk_transfer w data hn total read) am_refl
  rcases bex_scan w data hj hc hl lk sum hr hn blank np cp kg gh read ju with
      high|⟨q,t,y,hq,_,rq,tn,qd,cap⟩
  · exact .inl high
  obtain ⟨i,_,aq⟩ := cd_mul w ha hq
  have it := be_mono w hq ar (aq_comm w aq (cd_axis w hq)) (aq_comm w rq (cd_axis w hq))
  exact .inr (bmo_budget w hl lk sum (count_one w) hn hq hc kg (brv_unit w hk) gc am_one_left
    aq (within_trans w it tn) np cp gh qd cap am_one_left sq)

#print axioms bex_scan
#print axioms bex_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
