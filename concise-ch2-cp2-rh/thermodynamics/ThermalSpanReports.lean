import ThermalSpanPeak
import ThermalSpanNext
import ThermalSpanFit
import ThermalRetentionAdd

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

/-- Separate the complete peak test from the reports in the unique
    partition. The same measured sphere supplies both observations. -/
theorem thermal_span_reports (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
        rc_count Q e o e ∧ ro_positive Q e o e ∧
        (∀ m, ro_real_square Q e o m → ∃ x, RadiusPeak Q e o (SameRow Q x) x m) ∧
        (∀ i, rc_count Q e o i → ¬ SameRow Q i o →
          ∃ U' x m, RetentionAfter Q e o K L (SameRow Q o) i U' ∧
            RadiusPeak Q e o U' x m ∧ rc_count Q e o m ∧ ro_positive Q e o m) ∧
        ∀ U' x m, RadiusPeak Q e o U' x m →
          ∃ d n h c q t, K x x d ∧ RadiusPeak Q e o (RetainedRows Q e o K L U') d n ∧
            ro_less Q e o m n ∧ IntrinsicSum Q e m h ∧ am_mul Q e o h h c ∧
            am_mul Q e o h c d ∧ am_mul Q e o d d n ∧ IntrinsicSum Q q t e ∧
            ro_positive Q e o t ∧ am_mul Q e o h t e ∧ am_mul Q e o t m q ∧
            (∀ z, ap_value Q e o z z q → MatchedRows Q e o K L U' z) ∧
            (∀ a b, PeakReport Q e o K L U' q t d a b ↔
              ShellProjection Q e o m a ∧ SameRow Q a b) ∧
            ((¬ SameRow Q m o) → ∀ j, rc_count Q e o j → ¬ ReportCode Q e o
              (ShellProjection Q e o m) (PeakReport Q e o K L U' q t d) j) ∧
            (SpanReach Q e o q e ↔ rc_count Q e o m) ∧
            (SpanReach Q e o q e →
              UnitPartition Q e o q (SpanGrid Q e o q) ∧ ProjectionCensus Q e o m h c ∧
              (∀ a, (∃ v, am_mul Q e o t a v ∧ SpanGrid Q e o q v) ↔
                ShellProjection Q e o m a ∧ rc_count Q e o a) ∧
              ReportCode Q e o (fun a => ∃ v, am_mul Q e o t a v ∧ SpanGrid Q e o q v)
                (PeakReport Q e o K L U' q t d) h ∧
              ((¬ SameRow Q m o) → ∃ p T S, am_mul Q e o m p e ∧
                PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
                IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t) ∧
              ∃ H v u, IntrinsicSum Q e n H ∧ IntrinsicSum Q v u e ∧
                ro_positive Q e o u ∧ am_mul Q e o H u e ∧ am_mul Q e o u n v ∧
                (∀ z, ap_value Q e o z z v → MatchedRows Q e o K L (RetainedRows Q e o K L U') z) ∧
                SpanReach Q e o v e ∧ UnitPartition Q e o v (SpanGrid Q e o v))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  refine ⟨r,s,k,two,three,five,count_one w,ro_unit w,?_,?_,?_⟩
  · intro m nm
    obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
    obtain ⟨x,_,_,_,_,xx,_⟩ := thermal_curve_at w kc lp nm em
    exact ⟨x,am_refl,xx,fun _ _ xy yy =>
      thermal_le_same w (ap_unique w yy (ap_compat w xx xy xy am_refl))⟩
  · intro i ci ni
    obtain ⟨U',x,m,run,peak,cm,nm,_⟩ := thermal_retention_radius w kc lp ci ni
    exact ⟨U',x,m,run,peak,cm,roc_nonnegative w cm,nm⟩
  intro U' x m peak
  obtain ⟨d,n,h,c,kd,_,em,hh,hc,dd,mn,_,next,_,_,out⟩ := thermal_retained_peak w kc lp peak
  obtain ⟨q,t,qt,pt,ht,tm,sphere⟩ := thermal_span_sphere w kc lp peak.1 peak.2.1 em
  have nm := ro_diag w peak.2.1
  have ph := ro_rise w nm (ro_unit w) (an_swap w em)
  have read := thermal_peak_report w kc lp peak kd em qt pt ht tm sphere
    (fun y z my mz hit => out y z d (.inr ⟨my,mz,hit⟩) am_refl)
  have unitTest := thermal_span_return_iff w em qt pt ht
  refine ⟨d,n,h,c,q,t,kd,next,mn,em,hh,hc,dd,qt,pt,ht,tm,sphere,read,
    fun live => thermal_peak_no_tags w ⟨nm,live⟩ read,unitTest,?_⟩
  intro reach
  have cm := unitTest.mp reach
  have grid : ∀ a, (∃ v, am_mul Q e o t a v ∧ SpanGrid Q e o q v) ↔
      ShellProjection Q e o m a ∧ rc_count Q e o a := by
    intro a
    constructor
    · rintro ⟨_,ta,found⟩
      exact (thermal_span_grid w qt pt ph ht tm ta).mp found
    intro obs
    obtain ⟨v,ta,_⟩ := am_total w (ad_axis w tm) a
    exact ⟨v,ta,(thermal_span_grid w qt pt ph ht tm ta).mpr obs⟩
  refine ⟨thermal_span_cover w cm em qt pt ph ht tm,(thermal_census_shape w cm em hh).mpr
    ⟨am_refl,am_refl⟩,grid,thermal_peak_grid_code w cm em read (fun a => (grid a).mp),?_,
    thermal_span_next_cover w kc lp em qt pt ht hh hc dd next reach⟩
  intro live
  obtain ⟨p,_,_,_,mp,_⟩ := am_inverse w (am_star_axis w (ro_self w nm)) live
  obtain ⟨T,S,top,cold,_,_,tt,ss,_⟩ := thermal_span_fit w kc lp two three five cm live mp em qt pt ht
  exact ⟨p,T,S,mp,top,cold,tt,ss⟩

#print axioms thermal_span_reports
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
