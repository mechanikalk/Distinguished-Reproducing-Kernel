import ThermalSpanContact
import ThermalSpanFit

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

/-- Complementary measured radii always give a two-part return
    in both orders. Separate covers have a unique equality case.
    In the retained observations this characterizes the first
    positive stage and the coincidence of the two fitted ratios. -/
theorem thermal_dual_partition (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∀ q t, IntrinsicSum Q q t e → ro_positive Q e o q → ro_positive Q e o t →
        (∀ a, (ProjectionSpan Q e o q o a ∧ ProjectionSpan Q e o t a e) ↔ SameRow Q a t) ∧
        (∀ a, (ProjectionSpan Q e o t o a ∧ ProjectionSpan Q e o q a e) ↔ SameRow Q a q) ∧
        (((∃ R, UnitPartition Q e o q R) ∧ (∃ R, UnitPartition Q e o t R)) ↔ SameRow Q q t)) ∧
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
        rc_count Q e o e ∧ (¬ SameRow Q e o) ∧ rc_count Q e o r ∧
        (¬ SameRow Q r o) ∧ (¬ SameRow Q r e) ∧
        (∀ i, rc_count Q e o i → ∃ U', RetentionAfter Q e o K L (SameRow Q o) i U') ∧
        ∀ i U', ¬ SameRow Q i o → RetentionAfter Q e o K L (SameRow Q o) i U' →
          ∃ x z m p q t T S, RadiusPeak Q e o U' x m ∧ NearestContact Q e o U' z p ∧
            Q x z ∧ L x z o ∧ am_mul Q e o m p e ∧
            PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
            IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q q t e ∧
            ro_positive Q e o q ∧ ro_positive Q e o t ∧
            am_mul Q e o t m q ∧ am_mul Q e o q p t ∧
            (∀ y, ap_value Q e o y y q → MatchedRows Q e o K L U' y) ∧
            (∀ y, ap_value Q e o y y t → MatchedRows Q e o K L (SameRow Q z) y) ∧
            UnitPartition Q e o q (SpanGrid Q e o q) ∧
            (ProjectionSpan Q e o q o t ∧ ProjectionSpan Q e o t t e) ∧
            (ProjectionSpan Q e o t o q ∧ ProjectionSpan Q e o q q e) ∧
            ((∃ R, UnitPartition Q e o t R) ↔ SameRow Q i e) ∧
            (SameRow Q q t ↔ SameRow Q i e) ∧
            (SameRow Q S T ↔ SameRow Q i e) ∧
            (SameRow Q m e ↔ SameRow Q i e)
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
  have er := roc_next w two
  refine ⟨fun _ _ qt pq pt => ⟨fun _ => thermal_mixed_cut w qt pq pt,
    fun _ => thermal_mixed_cut w (an_swap w qt) pt pq,thermal_dual_cover w qt pq pt⟩,
    r,s,k,two,three,five,count_one w,am_one_live w,rc_succ (count_one w) two,
    (ro_rise w (ro_unit w).1 (ro_unit w) two).2,fun re => ro_strict w er (am_rev re),
    fun _ ci => thermal_retention_exists _ _ _ ci,?_⟩
  intro i U' ni run
  obtain ⟨_,x,m,z,p,cm,nm,_,_,peak,_,_,_,_,_,_,mp,_,hit,blank,near,_⟩ :=
    thermal_retained_contact w ee kc lp ni run
  obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
  obtain ⟨q,t,qt,pt,ht,tm,sphere⟩ := thermal_span_sphere w kc lp peak.1 peak.2.1 em
  obtain ⟨qp,other⟩ := thermal_span_contact w kc lp near.2.1 mp qt tm
  have ph := ro_rise w (roc_nonnegative w cm) (ro_unit w) (an_swap w em)
  have pq := ro_times w pt ⟨roc_nonnegative w cm,nm⟩ tm
  have cov := thermal_span_cover w cm em qt pt ph ht tm
  obtain ⟨T,S,top,cold,_,_,tt,ss,_,_,tie,_⟩ := thermal_span_fit w kc lp two three five cm nm mp em qt pt ht
  have first := thermal_span_first w kc lp ni run peak
  have eq := ((am_cancel w pt.2 tm (am_one_right w (ad_axis w tm))).symm).trans first
  have both := (thermal_dual_cover w qt pq pt).trans eq
  exact ⟨x,z,m,p,q,t,T,S,peak,near,hit,blank,mp,top,cold,tt,ss,qt,pq,pt,tm,qp,sphere,other,cov,
    (thermal_mixed_cut w qt pq pt).mpr am_refl,(thermal_mixed_cut w (an_swap w qt) pt pq).mpr am_refl,
    ⟨fun yes => both.mp ⟨⟨_,cov⟩,yes⟩,fun ie => (both.mpr ie).2⟩,eq,tie.trans first,first⟩

#print axioms thermal_dual_partition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
