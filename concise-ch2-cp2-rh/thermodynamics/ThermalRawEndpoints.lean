import ThermalRestorePair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At two positive ratios the original energy change is
    exactly T times the lower reading and S times the upper
    reading of one and the same translated interval. -/
theorem thermal_raw_endpoints (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (sh : IntrinsicSum Q S h T)
    (ps : ro_positive Q e o S) (ph : ro_positive Q e o h)
    (one : RadialCell Q e o X₁ A₁ B₁) (next : RadialCell Q e o X₂ A₂ B₂)
    (prod : am_mul Q e o X₁ X₂ F) (aa : IntrinsicSum Q A₁ A₂ a) (bb : IntrinsicSum Q B₁ B₂ b)
    (sa : am_mul Q e o S a l) (tb : am_mul Q e o T b u)
    (ta : am_mul Q e o T A U) (sb : am_mul Q e o S B V) (vg : IntrinsicSum Q V g U)
    (pg : ro_positive Q e o g)
    (td : am_mul Q e o T d i) (sd : am_mul Q e o S d j)
    (il : IntrinsicSum Q i l g) (ju : IntrinsicSum Q j u g) :
    ∃ C Z Y k J E I m n q v p t x y, am_mul Q e o S C T ∧
      (∃ a, hs_pair Q e o true e a e a C) ∧ am_mul Q e o C C Z ∧ am_mul Q e o Z F Y ∧
      IntrinsicSum Q h h k ∧ IntrinsicSum Q g k J ∧ ro_positive Q e o J ∧
      IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧
      am_mul Q e o T E m ∧ am_mul Q e o S I n ∧ IntrinsicSum Q n J m ∧
      RadialBand Q e o Y q v ∧ am_mul Q e o T q p ∧ am_mul Q e o S v t ∧
      IntrinsicSum Q d q x ∧ IntrinsicSum Q d v y ∧ EntropyBand Q e o d Y x y ∧
      am_mul Q e o T x J ∧ am_mul Q e o S y J ∧
      (∀ z c, EndpointTrial Q e o T S p t z c J ↔ SameRow Q z d ∧ SameRow Q c e) ∧
      ∀ z c, EntropyBand Q e o d Y z c ↔
        ∃ x y i j, EntropyBand Q e o d F x y ∧ EntropyBand Q e o o Z i j ∧
          IntrinsicSum Q x i z ∧ IntrinsicSum Q y j c := by
  have pt := ro_rise w ps.1 ph sh
  obtain ⟨C,form,sc⟩ := thermal_form_quotient w ps pt (.inr ⟨h,ph,sh⟩)
  obtain ⟨k,hh⟩ := (an_group w).reversible.toProbeSum.total h h
  obtain ⟨J,gk⟩ := (an_group w).reversible.toProbeSum.total g k
  have pj := ro_rise w pg.1 (ro_rise w ph.1 ph hh) gk
  obtain ⟨E,I,m,n,re,ri,te,si,nj⟩ := thermal_raw_change w two sh hh ta sb vg gk
  obtain ⟨Z,Y,q,v,p,t,cc,zy,band,tq,sv,lp,ut⟩ :=
    thermal_restore_pair w sh sc form one next prod aa bb sa tb hh
  have ip := az_rotate w il lp gk
  have jt := az_rotate w ju ut gk
  obtain ⟨x,dq⟩ := (an_group w).reversible.toProbeSum.total d q
  obtain ⟨y,dv⟩ := (an_group w).reversible.toProbeSum.total d v
  obtain ⟨b',tx,_⟩ := am_total w (ad_axis w td) x
  obtain ⟨c',sy,_⟩ := am_total w (ad_axis w sd) y
  have txj := am_move w tx am_refl am_refl ((an_group w).single (ag_distrib w dq td tq tx) ip)
  have syj := am_move w sy am_refl am_refl ((an_group w).single (ag_distrib w dv sd sv sy) jt)
  refine ⟨C,Z,Y,k,J,E,I,m,n,q,v,p,t,x,y,sc,form,cc,zy,hh,gk,pj,re,ri,te,si,nj,band,
    tq,sv,dq,dv,⟨q,v,band,dq,dv⟩,txj,syj,
    fun _ _ => thermal_trial_fixed w sh ph.2 pj td sd ip jt,?_⟩
  obtain ⟨a₁,_,hx,_⟩ := one
  obtain ⟨a₂,_,hy,_⟩ := next
  obtain ⟨z,cz⟩ := form
  have fform := thermal_realize w hx hy prod
  have zform := thermal_realize w cz cz cc
  obtain ⟨w',fw⟩ := fform
  have fz := aq_comm w zy (am_star_axis w (ro_self w (compact_positive w fw).1))
  exact fun _ _ => thermal_entropy_cut w (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
    fz ⟨w',fw⟩ zform

#print axioms thermal_raw_endpoints
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
