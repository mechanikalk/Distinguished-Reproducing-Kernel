import ThermalSpanDual
import ThermalSpanNext
import ThermalObservedExtrema
import ThermalRetentionExample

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

/-- The partner sphere at the nearest contact has the other
    quadrance. The two spans therefore compare actual inputs to L. -/
theorem thermal_span_contact (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (zz : ap_value Q e o z z p) (mp : am_mul Q e o m p e)
    (qt : IntrinsicSum Q q t e) (tm : am_mul Q e o t m q) :
    am_mul Q e o q p t ∧
      ∀ y, ap_value Q e o y y t → MatchedRows Q e o K L (SameRow Q z) y := by
  have qp := am_compose w tm mp (am_one_right w (ad_axis w tm))
  obtain ⟨H,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  have ph := ro_rise w (ro_diag w zz) (ro_unit w) (an_swap w ep)
  have rq := ad_axis w qp
  obtain ⟨_,qh,_⟩ := am_total w rq H
  have qe := am_move w qh am_refl am_refl
    ((an_group w).single (ag_distrib w ep (am_one_right w rq) qp qh) qt)
  obtain ⟨v,u,vu,_,hu,_,sphere⟩ :=
    thermal_span_sphere (U':=SameRow Q z) w kc lp am_refl zz ep
  have uq := (am_cancel w ph.2 hu (am_reverse w qe)).mpr am_refl
  have vt := (an_group w).cancel ((ag_rows w uq am_refl am_refl).mp (an_swap w vu)) qt am_refl
  exact ⟨qp,fun y yy => sphere y (ap_compat w yy am_refl am_refl (am_rev vt))⟩

/-- The peak is the unit exactly at the first positive observation.
    Both directions compare whole collections up to their readings. -/
theorem thermal_span_first (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ni : ¬ SameRow Q i o)
    (run : RetentionAfter Q e o K L (SameRow Q o) i U')
    (peak : RadiusPeak Q e o U' x m) :
    SameRow Q m e ↔ SameRow Q i e := by
  constructor
  · intro me
    have ci := thermal_retention_count run
    obtain ⟨a,ca,ea⟩ := thermal_count_before w ci ⟨roc_nonnegative w ci,ni⟩
    have le := (thermal_retained_count w kc lp ni run peak).2.2
    have ao := thermal_gap_vanishes w ea (roc_nonnegative w ca) le (am_rev me)
    exact am_rev ((rc_add_zero w ao).mp ea)
  intro ie
  have first : RetentionAfter Q e o K L (SameRow Q o) e
      (RetainedRows Q e o K L (SameRow Q o)) := by
    intro _ base next
    exact next o e _ (base o am_refl)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have agree := thermal_retention_unique w run e _ first ie
  exact thermal_peak_agreement w agree peak (thermal_retention_example w kc lp).2.1

#print axioms thermal_span_contact
#print axioms thermal_span_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
