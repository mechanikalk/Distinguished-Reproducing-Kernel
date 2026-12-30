import ThermalSpanBound
import ThermalCensusReturn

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

/-- On a positive count shell both fitted ratios can be found
    without enumerating reports. Their doubles are the left end of
    the last span and the right end of the first, respectively. -/
theorem thermal_span_fit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mp : am_mul Q e o m p e)
    (em : IntrinsicSum Q e m h) (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (ht : am_mul Q e o h t e) :
    ∃ T S, PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
      ro_positive Q e o T ∧ ro_positive Q e o S ∧
      IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧
      ro_less Q e o q e ∧ ro_less Q e o t e ∧
      (SameRow Q S T ↔ SameRow Q m e) ∧
      ∀ a b, ((∃ v, IntrinsicSum Q a a v ∧ ProjectionSpan Q e o q v e) ∧
        (∃ u, IntrinsicSum Q b b u ∧ ProjectionSpan Q e o q o u)) ↔
          SameRow Q a T ∧ SameRow Q b S := by
  have ph := ro_rise w (roc_nonnegative w cm) (ro_unit w) (an_swap w em)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨H,A,T,S,v,u,_,_,_,_,_,_,_,_,_,_,mh,hh,_,_,ase,top,cold,pT,pS,tt,ss,vu,tie,_⟩ :=
    thermal_contact_fit w kc lp two three five cm nm mp
  obtain ⟨_,hs,_⟩ := am_total w (ad_axis w ht) S
  have hh' := (ag_rows w ((an_group w).single mh (an_swap w em))
    ((an_group w).single mh (an_swap w em)) am_refl).mp hh
  have twice := ad_right w (an_group w) hh' hs hs ase
  obtain ⟨_,hu,_⟩ := am_total w (ad_axis w ht) u
  have he := am_move w hu am_refl am_refl ((an_group w).single (ag_distrib w ss hs hs hu) twice)
  have ut := (am_cancel w ph.2 he ht).mpr am_refl
  have vq := (an_group w).cancel ((ag_rows w ut am_refl am_refl).mp (an_swap w vu))
    (an_swap w qt) am_refl
  have tq := (ag_rows w am_refl am_refl vq).mp tt
  have st := (ag_rows w am_refl am_refl ut).mp ss
  have pq := ro_rise w pT.1 pT tq
  refine ⟨T,S,top,cold,pT,pS,tq,st,⟨t,pt,qt⟩,⟨q,pq,an_swap w qt⟩,tie,?_⟩
  intro a b
  constructor
  · rintro ⟨⟨v',aa,last⟩,⟨u',bb,first⟩⟩
    have ve := ((thermal_span_iff w qt pt).mp last).2.2
    have oe := ((thermal_span_iff w qt pt).mp first).2.2
    exact ⟨(am_cancel w pr.2 ((ri_double w two).mpr aa) ((ri_double w two).mpr tq)).mpr
      ((an_group w).cancel (an_swap w ve) (an_swap w qt) am_refl),
      (am_cancel w pr.2 ((ri_double w two).mpr bb) ((ri_double w two).mpr st)).mpr
        (am_rev ((rc_add_zero w am_refl).mp (an_swap w oe)))⟩
  rintro ⟨at',bs⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨q,(ag_rows w at' at' am_refl).mpr tq,(thermal_span_iff w qt pt).mpr
    ⟨pq.1,thermal_le_same w am_refl,qt⟩⟩,
    ⟨t,(ag_rows w bs bs am_refl).mpr st,(thermal_span_iff w qt pt).mpr
      ⟨ro_zero,⟨q,pq.1,(zero q).1⟩,(zero t).1⟩⟩⟩

#print axioms thermal_span_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
