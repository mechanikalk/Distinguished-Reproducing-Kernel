import RHGaugeLift
import RHPolarSpeed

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N T U V W Y Z : X × X}
variable {R S : (X × X) → (X × X) → Prop}

/-- Linear coefficient of p p* = 1 in the direction v. -/
def GaugeUnitJet (Q : X → X → Prop) (e o p v : X) :=
  ∃ a b c z, am_star Q e o p a ∧ am_star Q e o v b ∧
    am_mul Q e o v a c ∧ am_mul Q e o p b z ∧ IntrinsicSum Q c z o

/-- Differentiate the factorization j = r p at positive r, with
    real velocity s of the modulus and velocity v of the phase. -/
def GaugePhaseJet (Q : X → X → Prop) (e o j k p v : X) :=
  NormAt Q e o p e ∧ GaugeUnitJet Q e o p v ∧
  ∃ r s a b, ro_positive Q e o r ∧ am_mul Q e o r p j ∧
    am_star Q e o s s ∧ am_mul Q e o s p a ∧ am_mul Q e o r v b ∧ IntrinsicSum Q a b k

def GaugePhaseRate (Q : X → X → Prop) (e o j k p t : X) :=
  ∃ v, GaugePhaseJet Q e o j k p v ∧ am_mul Q e o t p v

theorem gauge_phase_tangent (w : rw_marked Q e o f M D P)
    (unit : NormAt Q e o p e) (tp : am_mul Q e o t p v) :
    GaugeUnitJet Q e o p v ↔ ∃ z, am_star Q e o t z ∧ IntrinsicSum Q t z o := by
  obtain ⟨a,pa,ua⟩ := unit
  have rt := ad_axis w tp
  have rp := am_star_axis w pa
  have va := am_compose w tp ua (am_one_right w rt)
  constructor
  · rintro ⟨b,c,i,z,pb,vc,vb,pc,iz⟩
    have it := am_congr w vb va am_refl (am_star_congr w pb pa am_refl)
    exact ⟨z,am_anti w vc (am_star_rev w pa) va pc,(ag_rows w it am_refl am_refl).mp iz⟩
  · rintro ⟨z,tz,zero⟩
    obtain ⟨c,_,vc,_⟩ := am_star_total w (am_closed w tp rp)
    obtain ⟨i,pc,_⟩ := am_total w rp c
    have zi := am_star_congr w tz (am_anti w vc (am_star_rev w pa) va pc) am_refl
    exact ⟨a,c,t,i,pa,vc,va,pc,(ag_rows w am_refl zi am_refl).mp zero⟩

theorem gauge_split (w : rw_marked Q e o f M D P) (part : PolarConnectionPart Q e o l t) :
    Aligned Q e t ∧ (∃ z, am_star Q e o t z ∧ IntrinsicSum Q t z o) ∧
      ∃ m, am_star Q e o m m ∧ IntrinsicSum Q m t l := by
  obtain ⟨b,c,lb,tt,bc⟩ := part
  have bl := am_star_rev w lb
  have rc := az_diff_axis w (am_star_axis w bl) (am_star_axis w lb) bc
  obtain ⟨_,rh,hh,_⟩ := polar_half w rc
  have rt := am_along rh (ri_half_unique w hh tt am_refl)
  obtain ⟨z,_,tz,_⟩ := am_star_total w rt
  have zero := polar_connection_part_skew w ⟨b,c,lb,tt,bc⟩ tz
  obtain ⟨m,bt⟩ := (an_group w).reversible.toProbeSum.total b t
  have mt := defect_assoc w bt tt bc
  exact ⟨rt,⟨z,tz,zero⟩,m,ap_star_add w bl tz bt (ro_back w mt zero),mt⟩

theorem gauge_join (w : rw_marked Q e o f M D P) (real : am_star Q e o m m)
    (skew : ∃ z, am_star Q e o t z ∧ IntrinsicSum Q t z o)
    (mt : IntrinsicSum Q m t l) : PolarConnectionPart Q e o l t := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨z,tz,inv⟩ := skew
  obtain ⟨c,tt⟩ := (an_group w).reversible.toProbeSum.total t t
  have one : PolarConnectionPart Q e o m o := ⟨m,o,real,(zero o).1,(zero m).2⟩
  have two : PolarConnectionPart Q e o t t :=
    ⟨z,c,tz,tt,az_rotate w (an_swap w inv) tt (zero t).1⟩
  exact polar_connection_part_add w one two mt (zero t).1

#print axioms GaugeUnitJet
#print axioms GaugePhaseJet
#print axioms GaugePhaseRate
#print axioms gauge_phase_tangent
#print axioms gauge_split
#print axioms gauge_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
