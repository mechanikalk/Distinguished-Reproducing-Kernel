import BSxReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d i m r s t u v x y : X}

/-- Adjoin one prime at each step. It must miss both the fixed
    exclusion and the product of all earlier choices. -/
def BIcProduct (Q : X → X → Prop) (e o t i u : X) : Prop :=
  ∀ R : X → X → Prop, (∀ j, SameRow Q j o → R j e) →
    (∀ j k d p v, R j d → IntrinsicSum Q j e k → CountPrime Q e o p →
      ¬ CountDvd Q e o p t → ¬ CountDvd Q e o p d → am_mul Q e o p d v → R k v) → R i u

theorem bic_data (w : rw_marked Q e o f M D P) (prod : BIcProduct Q e o t i u) :
    rc_count Q e o i ∧ rc_count Q e o u ∧ ¬ SameRow Q u o :=
  prod (fun j d => rc_count Q e o j ∧ rc_count Q e o d ∧ ¬ SameRow Q d o)
    (fun _ jo => ⟨rc_null jo,count_one w,am_one_live w⟩)
    (fun _ _ _ _ _ prev jk hp _ _ pd =>
      ⟨rc_succ prev.1 jk,count_mul w hp.1 prev.2.1 pd,aq_live w pd hp.2.1 prev.2.2⟩)

/-- The product can have any requested length beyond a fixed exclusion. -/
theorem bic_supply (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hi : rc_count Q e o i) :
    ∃ u, BIcProduct Q e o t i u := by
  refine rc_induct hi (fun j => ∃ d, BIcProduct Q e o t j d) ?_ ?_
  · exact fun j jo => ⟨e,fun _ start _ => start j jo⟩
  rintro j k _ ⟨d,prod⟩ jk
  obtain ⟨_,hd,nd⟩ := bic_data w prod
  obtain ⟨p,_,hp,_,pt,pd⟩ := bv_witness w (bv_join w (bv_keep ht nt) (bv_keep hd nd))
  obtain ⟨v,_,pv⟩ := cd_mul w hp.1 hd
  exact ⟨v,fun R start step => step j k d p v (prod R start step) jk hp pt pd pv⟩

/-- For s=d+1, multiplication by d takes the estimate at r to
    r times the next power of d. The extra copy fits under d times
    the current power of s. Thus r d^r ≤ d s^r. -/
theorem bic_rise (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (hr : rc_count Q e o r) (dx : rpow_at Q e o d r x) (sy : rpow_at Q e o s r y)
    (rx : am_mul Q e o r x u) (dy : am_mul Q e o d y v) :
    Within Q e o u v := by
  have hs := rc_succ hd ds
  refine rc_induct hr (fun i => ∀ x y a b,
    rpow_at Q e o d i x → rpow_at Q e o s i y →
    am_mul Q e o i x a → am_mul Q e o d y b → Within Q e o a b)
    ?_ ?_ x y u v dx sy rx dy
  · intro i io x y a b _ sy ix dy
    exact ⟨b,count_mul w hd (bmo_count w hs sy) dy,
      an_swap w ((rc_add_zero w ((am_zero w ix).mpr (.inl io))).mpr am_refl)⟩
  intro i j hi prev ij X' Y A B dX sY jX dY
  obtain ⟨x,dx,hx⟩ := bmo_pow w hd hi
  obtain ⟨y,sy,hy⟩ := bmo_pow w hs hi
  obtain ⟨a,_,ix⟩ := cd_mul w hi hx
  obtain ⟨b,hb,dy⟩ := cd_mul w hd hy
  obtain ⟨c,_,iX⟩ := cd_mul w hi (bmo_count w hd dX)
  obtain ⟨g,_,db⟩ := cd_mul w hd hb
  have xX := (rpow_step w dx ij).mp dX
  have yY := (rpow_step w sy ij).mp sY
  have cg := be_mono w hd (prev x y a b dx sy ix dy) (packet_commute w ix xX iX) db
  have Xb := be_mono w hd (bmo_mono w hd hs ⟨e,count_one w,ds⟩ dx sy) xX dy
  have byY := ad_right w (an_group w) ds dy am_one_left yY
  exact bds_harmonic_add w cg Xb (ad_right w (an_group w) ij iX am_one_left jX)
    (ag_distrib w byY db dy dY)

/-- At the common exponent dm we can cancel d and cover m copies
    of the smaller power with the larger one. -/
theorem bic_power (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ds : IntrinsicSum Q d e s) (hm : rc_count Q e o m) :
    ∃ r x y z, rc_count Q e o r ∧ rpow_at Q e o d r x ∧ rpow_at Q e o s r y ∧
      am_mul Q e o x m z ∧ Within Q e o z y := by
  obtain ⟨r,hr,dm⟩ := cd_mul w hd hm
  obtain ⟨x,dx,hx⟩ := bmo_pow w hd hr
  obtain ⟨y,sy,hy⟩ := bmo_pow w (rc_succ hd ds) hr
  obtain ⟨z,hz,xm⟩ := cd_mul w hx hm
  obtain ⟨u,_,rx⟩ := cd_mul w hr hx
  obtain ⟨v,_,dy⟩ := cd_mul w hd hy
  have dz := bhc_assoc w dm (aq_comm w xm (cd_axis w hm)) rx
  exact ⟨r,x,y,z,hr,dx,sy,xm,be_order w hd nd hz hy dz dy (bic_rise w hd ds hr dx sy rx dy)⟩

#print axioms BIcProduct
#print axioms bic_data
#print axioms bic_supply
#print axioms bic_rise
#print axioms bic_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
