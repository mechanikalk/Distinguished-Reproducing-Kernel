import ThermalSpanFit
import ThermalCensusGap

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

/-- Recover the allowed starts of an exact unit partition from the
    two perpendicular comparisons alone. Compare them with projection
    counts and the measured fitted ratios afterwards. -/
theorem thermal_span_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
        rc_count Q e o e ∧ ro_positive Q e o e ∧
        IntrinsicSum Q g g e ∧ ro_positive Q e o g ∧ ro_less Q e o g e ∧
        (¬ rc_count Q e o g) ∧ rc_count Q e o r ∧
        (∀ h, IntrinsicSum Q e g h → RadialLe Q e o h r) ∧
        (∀ n a, (∃ b, OrthogonalRead Q e o n a b) ↔ ShellProjection Q e o n a) ∧
        ∀ m, ro_real_square Q e o m →
          ∃ x h q t d c j, ap_value Q e o x x m ∧ ShellRow Q e o K L x h t d c j ∧
            IntrinsicSum Q e m h ∧ IntrinsicSum Q q t e ∧ ro_positive Q e o t ∧
            am_mul Q e o h t e ∧ am_mul Q e o t m q ∧
            (∀ u v, ProjectionSpan Q e o q u v ↔
              ro_real_square Q e o u ∧ RadialLe Q e o u q ∧ IntrinsicSum Q u t v) ∧
            (∀ a u, am_mul Q e o t a u →
              (SpanGrid Q e o q u ↔ ShellProjection Q e o m a ∧ rc_count Q e o a)) ∧
            (SpanReach Q e o q e ↔ rc_count Q e o m) ∧
            (∀ n, rc_count Q e o n → RadialLe Q e o h n →
              ((∃ R, UnitPartition Q e o q R) ↔ rc_count Q e o m)) ∧
            (rc_count Q e o m → UnitPartition Q e o q (SpanGrid Q e o q) ∧
              (∀ R, UnitPartition Q e o q R →
                ∀ u, SpanGrid Q e o q u ↔ ∃ v, R v ∧ SameRow Q v u) ∧
              ProjectionCensus Q e o m h c ∧ am_mul Q e o h h c ∧ hs_cube Q e o h d ∧
              ((¬ SameRow Q m o) → ∃ p T S, am_mul Q e o m p e ∧
                PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
                ro_positive Q e o T ∧ ro_positive Q e o S ∧
                IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧
                ro_less Q e o q e ∧ ro_less Q e o t e ∧ (SameRow Q S T ↔ SameRow Q m e) ∧
                ∀ a b, ((∃ v, IntrinsicSum Q a a v ∧ ProjectionSpan Q e o q v e) ∧
                  (∃ u, IntrinsicSum Q b b u ∧ ProjectionSpan Q e o q o u)) ↔
                    SameRow Q a T ∧ SameRow Q b S))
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
  obtain ⟨g,_,pg,_,_,ge,rg,_⟩ := thermal_census_shifts w two three
  refine ⟨r,s,k,g,two,three,five,count_one w,ro_unit w,(ri_double w two).mp rg,pg,ge,
    thermal_subunit_noncount w pg ge,rc_succ (count_one w) two,
    fun _ eh => thermal_le_add w (thermal_le_same w am_refl) (thermal_weak ge) eh two,
    fun _ _ => thermal_orthogonal_first w,?_⟩
  intro m nm
  obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
  obtain ⟨x,t,d,c,j,xx,row⟩ := thermal_curve_at w kc lp nm em
  obtain ⟨ht,hh,hc,_⟩ := thermal_coefficients w kc lp row
  have ph := compact_positive w row.1
  have pt := inverse_positive w ph ht
  have rt := ad_axis w (am_reverse w ht)
  obtain ⟨q,tm,_⟩ := am_total w rt m
  have qt := ag_distrib w (an_swap w em) tm (am_one_right w rt) (am_reverse w ht)
  refine ⟨x,h,q,t,d,c,j,xx,row,em,qt,pt,ht,tm,fun _ _ => thermal_span_iff w qt pt,
    fun _ _ => thermal_span_grid w qt pt ph ht tm,thermal_span_return_iff w em qt pt ht,
    fun _ => thermal_cover_iff w em qt pt ph ht tm,?_⟩
  intro cm
  have canonical := thermal_span_cover w cm em qt pt ph ht tm
  refine ⟨canonical,fun _ => thermal_cover_unique w qt pt canonical,
    (thermal_census_shape w cm em hh).mpr ⟨am_refl,am_refl⟩,hh,⟨c,hh,hc⟩,?_⟩
  intro live
  obtain ⟨p,_,_,_,mp,_⟩ := am_inverse w (am_star_axis w (ro_self w nm)) live
  obtain ⟨T,S,read⟩ := thermal_span_fit w kc lp two three five cm live mp em qt pt ht
  exact ⟨p,T,S,mp,read⟩

#print axioms thermal_span_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
