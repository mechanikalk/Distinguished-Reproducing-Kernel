import RHGaugeJet
import RHDeletionPair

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

/-- Compute the phase derivative from the two linearized equations.
    The real logarithmic speed disappears and only the skew part remains. -/
theorem gauge_rate (w : rw_marked Q e o f M D P)
    (phase : EndpointPhase Q e o j p) (nj : ¬ SameRow Q j o)
    (lj : am_mul Q e o l j k) :
    GaugePhaseRate Q e o j k p t ↔ PolarConnectionPart Q e o l t := by
  constructor
  · rintro ⟨v,⟨unit,tangent,r,s,a,b,pr,rp,ss,sp,rv,ab⟩,tp⟩
    have rr := ad_axis w rp
    obtain ⟨m,mr⟩ := ap_divide w rr (am_star_axis w ss) pr.2
    have rm := ad_axis w mr
    have mm := (real_multiple_iff w (ro_self w pr.1) pr.2 rm (aq_comm w mr rr)).mp ss
    have mj := contact_path w mr rp sp
    have tj := raq_cross w rp tp rv
    obtain ⟨n,rn,mt,_⟩ := ah_sum w rm (ad_axis w tp)
    obtain ⟨u,nu,_⟩ := am_total w rn j
    have rj := am_closed w rp (by
      obtain ⟨_,pa,_⟩ := unit
      exact am_star_axis w pa)
    have eq := (am_cancel w nj (aq_comm w nu rj) (aq_comm w lj rj)).mpr
      ((an_group w).single (ad_right w (an_group w) mt mj tj nu) ab)
    exact gauge_join w mm ((gauge_phase_tangent w unit tp).mp tangent)
      ((ag_rows w am_refl am_refl eq).mp mt)
  · intro part
    obtain ⟨unit,r,pr,rp⟩ := phase
    obtain ⟨rt,skew,m,mm,mt⟩ := gauge_split w part
    have rm := am_star_axis w mm
    obtain ⟨v,tp,_⟩ := am_total w rt p
    obtain ⟨s,mr,_⟩ := am_total w rm r
    obtain ⟨a,mj,_⟩ := am_total w rm j
    obtain ⟨b,tj,_⟩ := am_total w rt j
    have ss := ac_star_product w mm (ro_self w pr.1) mr mr
    exact ⟨v,⟨unit,(gauge_phase_tangent w unit tp).mpr skew,r,s,a,b,pr,rp,ss,
      am_compose w mr rp mj,raq_cross w tp rp tj,ad_right w (an_group w) mt mj tj lj⟩,tp⟩

theorem gauge_rate_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (lift : ChartLift Q e o R x y j) (step : GaugeStep Q e o R y j u v k)
    (phase : EndpointPhase Q e o j p) :
    ∃ t, GaugePhaseRate Q e o j k p t ∧ ∀ z, GaugePhaseRate Q e o j k p z → z = t := by
  obtain ⟨_,_,_,_,_,ky,_⟩ := step
  obtain ⟨l,lj⟩ := ap_divide w (chart_factor_axis w lift) (ad_axis w ky) lift.1
  obtain ⟨t,part⟩ := polar_connection_part_total w (ad_axis w lj)
  refine ⟨t,(gauge_rate w phase lift.1 lj).mpr part,?_⟩
  intro z other
  exact pin (rw_exact pin (gauge_split w part).1)
    (polar_connection_part_unique w ((gauge_rate w phase lift.1 lj).mp other) part)

theorem gauge_change (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j) (step : GaugeStep Q e o R y j u v k)
    (xx : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (yy : hs_pair Q e o sign e y e y b) (pb : ro_positive Q e o b)
    (phase : EndpointPhase Q e o j p) (rate : GaugePhaseRate Q e o j k p t)
    (src : PolarConnection Q e o sign x u r) (dst : PolarConnection Q e o sign y v s) :
    IntrinsicSum Q t s r := by
  obtain ⟨_,_,_,_,_,ky,_⟩ := id step
  obtain ⟨l,lj⟩ := ap_divide w (chart_factor_axis w lift) (ad_axis w ky) lift.1
  exact gauge_shift w pin law full lift step xx pd yy pb lj
    ((gauge_rate w phase lift.1 lj).mp rate) src dst

#print axioms gauge_rate
#print axioms gauge_rate_total
#print axioms gauge_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
